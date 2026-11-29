"""Compiled (numba) Dormand-Prince 5(4) integrator for the 3-species + habitat reintroduction model.
State z = (ln x1, ln x2, ln x3, h).  mode 0 = absence of species k, mode 1 = after release."""
import math
import numpy as np
from numba import njit

LOGDEAD = math.log(1e-12)

@njit(cache=True)
def rhs(z, A, r, k, beta, hstar, eps, kappa, mode, out, floor):
    x0 = math.exp(min(z[0], 50.0)); x1 = math.exp(min(z[1], 50.0)); x2 = math.exp(min(z[2], 50.0))
    xs = (x0, x1, x2)
    for i in range(3):
        g = r[i] - A[i, 0] * x0 - A[i, 1] * x1 - A[i, 2] * x2
        if i == k:
            g += beta * (z[3] - hstar)
        if z[i] <= floor:
            g = 0.0  # absorbing: a species that falls to the floor is gone for good
        out[i] = g
    if mode == 0:
        out[k] = 0.0
        out[3] = -eps * z[3]
    else:
        xk = xs[k]
        out[3] = eps * (xk / (xk + kappa) - z[3])

@njit(cache=True)
def integrate(z0, t1, A, r, k, beta, hstar, eps, kappa, mode, rtol, atol, tailfrac, floor=LOGDEAD):
    """Returns (z_final, tail_min, tail_max) where tail is t > (1 - tailfrac) t1."""
    c2, c3, c4, c5 = 1/5, 3/10, 4/5, 8/9
    a21 = 1/5
    a31, a32 = 3/40, 9/40
    a41, a42, a43 = 44/45, -56/15, 32/9
    a51, a52, a53, a54 = 19372/6561, -25360/2187, 64448/6561, -212/729
    a61, a62, a63, a64, a65 = 9017/3168, -355/33, 46732/5247, 49/176, -5103/18656
    b1, b3, b4, b5, b6 = 35/384, 500/1113, 125/192, -2187/6784, 11/84
    e1, e3, e4, e5, e6, e7 = 71/57600, -71/16695, 71/1920, -17253/339200, 22/525, -1/40
    z = z0.copy(); t = 0.0; h = 1e-3
    k1 = np.empty(4); k2 = np.empty(4); k3 = np.empty(4); k4 = np.empty(4)
    k5 = np.empty(4); k6 = np.empty(4); k7 = np.empty(4); y = np.empty(4); zn = np.empty(4)
    tmin = np.full(4, 1e300); tmax = np.full(4, -1e300)
    tstart = (1.0 - tailfrac) * t1
    rhs(z, A, r, k, beta, hstar, eps, kappa, mode, k1, floor)
    nstep = 0
    while t < t1:
        if nstep >= 3000000:
            z[:] = np.nan
            break
        if t + h > t1: h = t1 - t
        for i in range(4): y[i] = z[i] + h * a21 * k1[i]
        rhs(y, A, r, k, beta, hstar, eps, kappa, mode, k2, floor)
        for i in range(4): y[i] = z[i] + h * (a31 * k1[i] + a32 * k2[i])
        rhs(y, A, r, k, beta, hstar, eps, kappa, mode, k3, floor)
        for i in range(4): y[i] = z[i] + h * (a41 * k1[i] + a42 * k2[i] + a43 * k3[i])
        rhs(y, A, r, k, beta, hstar, eps, kappa, mode, k4, floor)
        for i in range(4): y[i] = z[i] + h * (a51 * k1[i] + a52 * k2[i] + a53 * k3[i] + a54 * k4[i])
        rhs(y, A, r, k, beta, hstar, eps, kappa, mode, k5, floor)
        for i in range(4): y[i] = z[i] + h * (a61 * k1[i] + a62 * k2[i] + a63 * k3[i] + a64 * k4[i] + a65 * k5[i])
        rhs(y, A, r, k, beta, hstar, eps, kappa, mode, k6, floor)
        for i in range(4): zn[i] = z[i] + h * (b1 * k1[i] + b3 * k3[i] + b4 * k4[i] + b5 * k5[i] + b6 * k6[i])
        rhs(zn, A, r, k, beta, hstar, eps, kappa, mode, k7, floor)
        err = 0.0
        for i in range(4):
            ei = h * (e1 * k1[i] + e3 * k3[i] + e4 * k4[i] + e5 * k5[i] + e6 * k6[i] + e7 * k7[i])
            sc = atol + rtol * max(abs(z[i]), abs(zn[i]))
            err = max(err, abs(ei) / sc)
        nstep += 1
        if err <= 1.0:
            t += h
            for i in range(4):
                z[i] = max(zn[i], floor - 1.0) if i < 3 else zn[i]
                k1[i] = k7[i]
            if t >= tstart:
                for i in range(4):
                    if z[i] < tmin[i]: tmin[i] = z[i]
                    if z[i] > tmax[i]: tmax[i] = z[i]
            fac = 0.9 * (1.0 / max(err, 1e-10)) ** 0.2
            h *= min(5.0, max(0.2, fac))
        else:
            h *= max(0.1, 0.9 * (1.0 / err) ** 0.25)
        if h < 1e-12: h = 1e-12
    return z, tmin, tmax
