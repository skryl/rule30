import Rule30.CompassStock

/-!
A natural number represents a finite set of short words. Bit i
indicates membership of the word with numeral i. A simultaneous
permutation of these membership bits carries every allowed word
through one gate, keeping the certificates small.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Cases

def all (n : Nat) := ((1:Nat) <<< n)-1

def band : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i =>
    if i=n then all (2^n) <<< (2^n)
    else let m := band n i; m ||| (m <<< (2^n))

def drop (s q : Nat) := s ^^^ (s &&& q)

def switch (s n i : Nat) :=
  let m := band n (i+1) ||| band n (i+2)
  let h := s &&& m
  let b := band n i
  drop s m ||| ((drop h b) <<< (2^i)) ||| ((h &&& b) >>> (2^i))

def sweep (s n : Nat) : Nat → Nat
  | 0 => s
  | i+1 => switch (sweep s n i) n i

def grow (s n : Nat) : Nat → Nat
  | 0 => s
  | i+1 => let t := grow s n i; t ||| (t <<< (2^(n+i)))

def clip (s n : Nat) := (s ||| (s >>> (2^n))) &&& all (2^n)

def openAt (s n i : Nat) :=
  drop (s ||| (s <<< (2^i))) (band n i)

def spread (s n : Nat) : Nat → Nat
  | 0 => s
  | i+1 => openAt (spread s n i) (n+1) (n-1-i)

def closeAt (s n i : Nat) :=
  drop (s ||| (s >>> (2^i))) (band n (i+1))

def gather (s n : Nat) : Nat → Nat
  | 0 => drop (s ||| (s >>> 1)) (band (n+1) 0)
  | i+1 => closeAt (gather s n i) (n+1) i

def push (s n p : Nat) :=
  spread ((spread s n n) <<< (p/2)) (n+1) (n+1) <<< (p%2)

def trim (s n : Nat) : Nat → Nat
  | 0 => s
  | d+1 => let k := n-1-d; gather (trim s n d) k k

def step (s w p d : Nat) : Nat :=
  let n := w+d
  let x := push (grow s w d) n p
  let y := sweep x (n+2) n
  trim (clip (clip y (n+1)) n) n d

def phases : List (Nat × Nat) :=
  [(2,1),(3,1),(1,0),(2,2),(1,0),(2,2),(1,0),(2,2),(1,0),(3,3)]

def hop (s w : Nat) := phases.foldl (fun t p => step t w p.1 p.2) s

def select (f w : Nat) := grow f 3 (w-3)

def reach (f w : Nat) : Nat → Nat
  | 0 => select f w
  | n+1 => hop (reach f w n) w &&& select f w

end Rule30.Rotor.Front.Pair.Compass.Cases
