import Rule30.Crossing.EchoStart

/-!
A finite list of independently initialized pairs can precede the
two-bit stream. The mode is selected by one later command. The bit
sent down the stream is computed by the initialized pairs.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo
open Packet Plan.Packed Routing Strip
open Switch (Pair)

def tape (c : Bool) : List Pair → Row
  | [] => input c
  | p::ps => (command p.1 p.2).load (tape c ps)

variable {x : Row} {c b : Bool} {s p : Pair} {ps : List Pair}

theorem supply (h : Same x (tape c (p::ps)) 0) :
    (command p.1 p.2).Present x ∧ Same (stage x 1) (tape c ps) 0 := by
  obtain ⟨p0,q⟩ := Banks.loaded (Waves.safe p.1 p.2) (tape c ps)
  have cmd := Op.Present.other p0 (y:=x) h
  rw [show 1=0+1 from rfl,Waves.step x p.1 p.2,Waves.zero]
  exact ⟨cmd,fun i hi => (Waves.safe p.1 p.2 cmd h i hi).trans (q i hi)⟩

theorem consumed (as : List Pair) (h : Same x (tape c (as ++ ps)) 0) :
    Same (stage x as.length) (tape c ps) 0 := by
  induction as generalizing x with
  | nil => rw [List.length_nil,Waves.zero];exact h
  | cons p as ih =>
    rw [List.length_cons,show as.length+1=1+as.length by omega,stage_add]
    exact ih (supply (c:=c) (p:=p) (ps:=as++ps) h).2

theorem fixed (c : Bool) (n : Nat) (xs : List Pair) (len : xs.length=3*n) :
    Same (tape c xs) ground (stop (n+1)) := by
  induction n generalizing xs with
  | zero =>
    obtain rfl : xs=[] := List.eq_nil_of_length_eq_zero len
    exact initial c
  | succ n ih =>
    match xs with
    | [] | [_] | [_,_] => simp at len <;> omega
    | a::b::d::ts =>
      have e : ts.length=3*n := by simp at len;omega
      have p := consumed (c:=c) (x:=tape c (a::b::d::ts)) [a,b,d] (ps:=ts) (fun _ _ => rfl)
      exact shield (fun i hi => (p i (by unfold stop at hi;omega)).trans (ih ts e i hi))

def seed (c v : Bool) (ps : List Pair) : Row := fun i =>
  if i<0 then tape c (padded ps) i else (Switch.packet true v).testBit i.toNat

theorem fixed_tails (c v : Bool) (ps : List Pair) :
    (∀ i : Int, i < stop (groups ps+1) →
      seed c v ps (i-2661) = seed c v ps i ∧ seed c v ps i = ground i) ∧
    (∀ i : Int, 5 < i → seed c v ps i = false) := by
  have q := fixed c (groups ps) _ (aligned ps)
  refine ⟨?_,?_⟩
  · intro i hi
    have z : i< -1900 := by unfold stop at hi;omega
    rw [seed,seed,if_pos (by omega),if_pos (by omega),q i hi,q (i-2661) (by omega),periodic i z]
    exact ⟨rfl,rfl⟩
  intro i hi
  rw [seed,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show Switch.packet true v < 2^6 by cases v <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

def Carry (x : Row) (s : Pair) (c : Bool) (ps : List Pair) :=
  Same x (tape c ps) 0 ∧ Switch.bank x s.1 s.2

theorem init (c v : Bool) (ps : List Pair) : Carry (seed c v ps) (true,v) c (padded ps) := by
  refine ⟨fun _ hi => if_pos hi,?_⟩
  intro i _
  rw [seed,if_neg (by omega),show (0+(i:Int)).toNat=i by omega]

theorem Carry.pass (h : Carry x s c (p::ps)) (f g : Pair) :
    let r := earlier s p f
    let q := later s r g
    Switch.bank (preload x) p.1 p.2 ∧
    Switch.bank (wrote x f) r.1 r.2 ∧
    Switch.bank (again x f g) q.1 q.2 ∧
    Carry (out x f g) (dispatch r q) c ps := by
  obtain ⟨cmd,z⟩ := supply h.1
  rw [show 1=0+1 from rfl,Waves.step x p.1 p.2,Waves.zero] at z
  have m := both cmd h.2 f g
  exact ⟨loaded cmd,m.1,m.2.1,
    fun i hi => (restored cmd h.2 f g i hi).trans (z i hi),m.2.2⟩

theorem Carry.step (h : Carry x s c (p::ps)) :
    Carry (stage x 1) (next s p) c ps := by
  rw [←none];exact (h.pass clean clean).2.2.2

theorem Carry.through (as : List Pair) (h : Carry x s c (as ++ ps)) :
    Carry (stage x as.length) (send s as) c ps := by
  induction as generalizing s x with
  | nil => rw [List.length_nil,Waves.zero];exact h
  | cons p as ih =>
    rw [List.length_cons,show as.length+1=1+as.length by omega,stage_add]
    exact ih (Carry.step h)

theorem Carry.starts {n : Nat} (h : Carry x s c (ps ++ pads n)) (hs : Live s)
    (sent : send s ps = (true,b)) :
    Ready (shift (stage x (ps ++ pads n).length) 3) c b := by
  have p := Carry.through (ps++pads n) (ps:=[]) (x:=x) (s:=s) (c:=c) (by simpa using h)
  rw [send_append,neutral n (send_live hs _),sent] at p
  exact In.ready (show In _ c b from p)

theorem normal (c v : Bool) (ps : List Pair) :
    let k := (padded (layout ps)).length
    Ready (shift (stage (seed c v (layout ps)) k) 3) c (parity v ps) :=
  Carry.starts (ps:=layout ps) (n:=(layout ps).length) (init _ _ _)
    (by unfold Live;cases v <;> decide) (carried _ _)

/-- An edit of the first high result changes the bit used at all
subsequent addresses, even after an arbitrary initialized word. -/
theorem changed (c v a b : Bool) (ps : List Pair) (m : Bool) :
    let k := (padded (job a b ps)).length
    let x := seed c v (job a b ps)
    let y := stage (out x clean (false,m)) (k-1)
    Ready (shift y 3) c (parity (v ^^ m ^^ b) ps) := by
  let k := (padded (job a b ps)).length
  let x := seed c v (job a b ps)
  let tail := rest a b ++ layout ps
  have len : k = (tail ++ pads (job a b ps).length).length+1 := by
    unfold k padded
    rw [show job a b ps=(a,true)::tail from rfl,List.cons_append,List.length_cons]
  have h := init c v (job a b ps)
  change Carry x (true,v) c ((a,true)::(tail ++ pads (job a b ps).length)) at h
  have e := (h.pass clean (false,m)).2.2.2
  have z : dispatch (earlier (true,v) (a,true) clean)
      (later (true,v) (earlier (true,v) (a,true) clean) (false,m)) =
      router a (v ^^ m) := by cases a <;> cases v <;> cases m <;> decide
  rw [z] at e
  have g : send (router a (v ^^ m)) tail = (true,parity (v ^^ m ^^ b) ps) := by
    rw [show tail=rest a b ++ layout ps from rfl,send_append,return_bit,carried]
  have p := e.starts (by unfold Live;cases a <;> cases v <;> cases m <;> decide) g
  dsimp only
  rw [show (padded (job a b ps)).length=k from rfl,len,Nat.add_sub_cancel]
  exact p

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo
