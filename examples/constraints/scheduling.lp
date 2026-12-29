% Schedule tasks on machines with clingcon (see README.md for its installation).
%
% machine\1 and duration\1 are functions of funasp, and the starting times are
% integer variables of clingcon.

task(a;b;c;d).

{ machine(T) := 1..2 } = 1 :- task(T).

&int { duration\1 }.
duration(a) := 3.
duration(b) := 2.
duration(c) := 4.
duration(d) := duration(b)+machine(d).

&dom { 0..20 } = start(T) :- task(T).

% Tasks on the same machine do not overlap.
{ before(S,T); before(T,S) } = 1 :- task(S), task(T), S < T, machine(S) = machine(T).
&sum { start(S); duration(S) } <= start(T) :- before(S,T).

&sum { start(T); duration(T) } <= end :- task(T).
&minimize { end }.

late(T) :- task(T), not &sum { start(T) } < duration(b).

#show machine\1.
#show late/1.
