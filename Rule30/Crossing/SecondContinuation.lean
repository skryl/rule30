import Rule30.Crossing.SecondDock

/-!
Any finite list of loaded destinations can precede the same infinite
terminal clock. The clock starts with the computed outgoing sender
and copies both of its bits to fresh physical sites indefinitely.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock
open Packet Plan.Packed Routing Strip
open Switch (Pair)

def tape : List Pair → Row
  | [] => ground
  | p::ps => (command p.1 p.2).load (tape ps)

variable {x : Row} {s p : Pair} {ps : List Pair}

theorem supply (h : Same x (tape (p::ps)) 0) :
    (command p.1 p.2).Present x ∧ Same (stage x 1) (tape ps) 0 := by
  obtain ⟨c,q⟩ := Banks.loaded (Waves.safe p.1 p.2) (tape ps)
  have cmd := Op.Present.other c (y:=x) h
  rw [show 1=0+1 from rfl,Waves.step x p.1 p.2,Waves.zero]
  exact ⟨cmd,fun i hi => (Waves.safe p.1 p.2 cmd h i hi).trans (q i hi)⟩

theorem consumed (as : List Pair) (h : Same x (tape (as ++ ps)) 0) :
    Same (stage x as.length) (tape ps) 0 := by
  induction as generalizing x with
  | nil => rw [List.length_nil,Waves.zero];exact h
  | cons p as ih =>
    rw [List.length_cons,show as.length+1=1+as.length by omega,stage_add]
    exact ih (supply (p:=p) (ps:=as++ps) h).2

theorem fixed (n : Nat) (xs : List Pair) (len : xs.length=3*n) :
    Same (tape xs) ground (stop n) := by
  induction n generalizing xs with
  | zero =>
    obtain rfl : xs=[] := List.eq_nil_of_length_eq_zero len
    exact fun _ _ => rfl
  | succ n ih =>
    match xs with
    | [] | [_] | [_,_] => simp at len <;> omega
    | a::b::c::ts =>
      have e : ts.length=3*n := by simp at len;omega
      have p := consumed (x:=tape (a::b::c::ts)) [a,b,c] (ps:=ts) (fun _ _ => rfl)
      exact shield (fun i hi => (p i (by unfold stop at hi;omega)).trans (ih ts e i hi))

def pads (n : Nat) := List.replicate (2*(n%3)) ((true,true) : Pair)
def padded (ps : List Pair) := ps ++ pads ps.length
def groups (ps : List Pair) := (padded ps).length/3

theorem aligned (ps : List Pair) : (padded ps).length=3*groups ps := by
  simp only [groups,padded,List.length_append,pads,List.length_replicate];omega

theorem neutral (n : Nat) (h : Live s) : send s (pads n) = s := by
  unfold pads
  obtain ⟨a,b⟩ := s
  unfold Live at h
  rcases show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega with e|e|e <;>
    rw [e] <;> revert h <;> cases a <;> cases b <;> decide +kernel

def seed (s : Pair) (ps : List Pair) : Row := fun i =>
  if i<0 then tape (padded ps) i else (Switch.packet s.1 s.2).testBit i.toNat

theorem fixed_tails (s : Pair) (ps : List Pair) :
    (∀ i : Int, i < stop (groups ps) →
      seed s ps (i-2661) = seed s ps i ∧ seed s ps i = ground i) ∧
    (∀ i : Int, 5 < i → seed s ps i = false) := by
  have q := fixed (groups ps) _ (aligned ps)
  refine ⟨?_,?_⟩
  · intro i hi
    have z : i< -1900 := by unfold stop at hi;omega
    rw [seed,seed,if_pos (by omega),if_pos (by omega),q i hi,q (i-2661) (by omega),periodic i z]
    exact ⟨rfl,rfl⟩
  intro i hi
  rw [seed,if_neg (by omega)]
  obtain ⟨u,v⟩ := s
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show Switch.packet u v < 2^6 by cases u <;> cases v <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

def Carry (x : Row) (s : Pair) (ps : List Pair) :=
  Same x (tape ps) 0 ∧ Switch.bank x s.1 s.2

theorem init (s : Pair) (ps : List Pair) : Carry (seed s ps) s (padded ps) := by
  refine ⟨fun _ hi => if_pos hi,?_⟩
  intro i _
  rw [seed,if_neg (by omega),show (0+(i:Int)).toNat=i by omega]

theorem Carry.pass (h : Carry x s (p::ps)) (f g : Pair) :
    let r := earlier s p f
    let q := later s r g
    Switch.bank (preload x) p.1 p.2 ∧
    Switch.bank (wrote x f) r.1 r.2 ∧
    Switch.bank (again x f g) q.1 q.2 ∧
    Carry (out x f g) (dispatch r q) ps := by
  obtain ⟨cmd,z⟩ := supply h.1
  rw [show 1=0+1 from rfl,Waves.step x p.1 p.2,Waves.zero] at z
  have m := both cmd h.2 f g
  exact ⟨loaded cmd,m.1,m.2.1,
    fun i hi => (restored cmd h.2 f g i hi).trans (z i hi),m.2.2⟩

theorem Carry.step (h : Carry x s (p::ps)) :
    Carry (stage x 1) (next s p) ps := by
  rw [←none];exact (h.pass clean clean).2.2.2

theorem Carry.through (as : List Pair) (h : Carry x s (as ++ ps)) :
    Carry (stage x as.length) (send s as) ps := by
  induction as generalizing s x with
  | nil => rw [List.length_nil,Waves.zero];exact h
  | cons p as ih =>
    rw [List.length_cons,show as.length+1=1+as.length by omega,stage_add]
    exact ih (Carry.step h)

theorem Carry.endless {n : Nat} (h : Carry x s (ps ++ pads n)) (hs : Live s) :
    Ready (stage x (ps ++ pads n).length) (send s ps) := by
  have p := Carry.through (ps++pads n) (ps:=[]) (x:=x) (s:=s) (by simpa using h)
  rw [send_append,neutral n (send_live hs _)] at p
  exact ⟨p.1,p.2,send_live hs _⟩

theorem endless (hs : Live s) (ps : List Pair) (k : Nat) :
    Ready (shift (stage (seed s ps) (padded ps).length) k) (send s ps) :=
  (Carry.endless (ps:=ps) (n:=ps.length) (init _ _) hs).all k

theorem continuous (hs : Live s) (ps : List Pair) (k : Nat) :
    let y := shift (stage (seed s ps) (padded ps).length) k
    Switch.bank (before y) true true ∧
    Switch.bank (shift y 1) (send s ps).1 (send s ps).2 ∧
    Same (shift y 1) ground 0 := by
  have z := endless hs ps k
  exact ⟨z.preload,(z.all 1).2.1,(z.all 1).1⟩

end Rule30.PhaseReader.Memory.Route.Waves.Dock
