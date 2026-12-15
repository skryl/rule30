import Rule30.ForwardLoomMemoryRelay

/-! All returns below are on the same row. At the last one, changing
the newly written memory cell alone prevents every future report. -/
namespace Rule30.ForwardLoom.Memory
open Rotor.Front.Pair.Compass.Queue.Flare
open Relay (depth tape)
open Center (word_bit)
open Center.Reverse (word short)
open Valve (join aligned probe At)

def saved (m : Nat) (b : Bool) (j : Nat) := if j=index m then b else false

variable {x : Row} {m j s : Nat} {b : Bool}

theorem holds (m : Nat) (b : Bool) (j : Nat) (e : j≤index m) :
    Loaded (run (raw m b) (11*j)) 11 (saved m b j) := by
  rw [saved]
  split
  · rename_i h
    subst j
    cases b
    · exact repeated _ _ _ (.inl rfl)
    exact written (marked m).2
  exact repeated _ _ _ (.inr (by omega))

theorem before (m : Nat) (b : Bool) (j : Nat) (e : j≤index m) :
    let x := run (raw m b) (11*j-1)
    x 163=false ∧ x 164=false ∧ x 165=saved m b j ∨ j=0 := by
  by_cases a : j=0
  · exact Or.inr a
  left
  by_cases u : b=false ∨ j<index m
  · have p (i : Int) (hi : i≤165) :
        run (raw m b) (11*j-1) i=bit (38-39+i) := by
      rw [earlier (top m b) _ (fun v hv =>
        noReport m b v (u.imp_right (fun _ => by dsimp [point];omega))) _ hi]
      apply same
      omega
    have f : saved m b j=false := by
      rw [saved]
      split
      · exact u.resolve_right (by omega)
      rfl
    rw [p _ (by decide),p _ (by decide),p _ (by decide),f]
    decide
  have z : b=true := by cases b <;> simp_all
  rw [z,show j=index m by omega,saved,if_pos rfl]
  exact preparing (marked m).1

theorem same (m : Nat) (b : Bool) (s : Nat) (e : s≤point m) (i : Int) (h : -134≤i) :
    run (initial m b) s i=run (raw m b) s i :=
  Valve.above _ _ _ _ (by dsimp [Valve.ray,expiry];omega)

theorem data (m : Nat) (b : Bool) (j : Nat) (e : j≤index m) :
    let y := run (initial m b) (11*j)
    y 163=false ∧ y 164=saved m b j ∧ y 165=true := by
  have u : 11*j≤point m := by dsimp [point];omega
  dsimp only
  rw [same m b _ u _ (by decide),same m b _ u _ (by decide),same m b _ u _ (by decide)]
  exact (holds m b j e).read

theorem write (m : Nat) (b : Bool) (j : Nat) (h : 0<j) (e : j≤index m) :
    let y := run (initial m b) (11*j-1)
    y 163=false ∧ y 164=false ∧ y 165=saved m b j ∧ step y 164=y 165 := by
  have u := (before m b j e).resolve_right (by omega)
  have v : 11*j-1≤point m := by dsimp [point];omega
  have p := (same m b _ v _ (by decide)).trans u.1
  have q := (same m b _ v _ (by decide)).trans u.2.1
  have r := (same m b _ v _ (by decide)).trans u.2.2
  refine ⟨p,q,r,?_⟩
  dsimp only
  rw [step,show (164:Int)-1=163 by decide,show (164:Int)+1=165 by decide,p,q,
    localRule,Bool.false_or,Bool.false_xor]

theorem alignment (m : Nat) : aligned 11 (expiry m) := by
  dsimp [aligned,expiry,point]
  omega

theorem present (m : Nat) (b : Bool) :
    run (initial m b) (point m)=join (run (raw m b) (point m)) (due 10+11) := by
  rw [initial,Valve.countdown (by dsimp [expiry];omega)]
  · rw [show expiry m-point m=due 10+11 by dsimp [expiry,due,flightTime];omega]
  intro s hs i hi
  rw [raw,Valve.rail (Valve.start m b) (by decide) _
    (fun u hu => noReport m b u (.inr (by omega))) i hi,Valve.plain]
  apply Rotor.Front.Pair.Compass.Queue.Flare.same
  dsimp [expiry,point] at *
  omega

theorem Loaded.erase (h : Loaded x 11 true) : Loaded (Copy.flip x 164) 11 false := by
  constructor
  · intro i hi
    rw [Copy.flip,if_neg (by dsimp [site] at hi;omega),h.1 _ hi]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases e : i<14
  · rw [word_bit _ _ e,Copy.flip,←word_bit x (site 11) e,h.2]
    have f : ∀ i : Fin 14,
        (if site 11+↑i.val=164 then !(value true).testBit i.val else
          (value true).testBit i.val)=(value false).testBit i.val := by decide +kernel
    exact f ⟨i,e⟩
  have q := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 14≤i by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) q),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : value false<2^14) q)]

theorem indispensable (m : Nat) :
    let y := run (initial m true) (point m)
    At y 300 ∧ y 164=true ∧ y 165=true ∧ ¬probe.eventually (Copy.flip y 164) := by
  have p := written (marked m).2
  have q := data m true (index m) (by omega)
  simp only [saved,if_pos rfl] at q
  refine ⟨?_,q.2.1,q.2.2,?_⟩
  · rw [present]
    exact (Loaded.route (n:=10) p).2 rfl
  rw [present]
  have e : ∀ z, Copy.flip (join z (due 10+11)) 164=join (Copy.flip z 164) (due 10+11) := by
    intro z
    funext i
    simp only [Copy.flip,join]
    split <;> split <;> first | rfl | dsimp [Valve.ray,due,flightTime] at *;omega
  rw [e,(Loaded.route (n:=10) p.erase).1]
  decide

end Rule30.ForwardLoom.Memory
