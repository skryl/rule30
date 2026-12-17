import Rule30.PentaTollSwiftWakeSplit

/-!
Two different carry results cause fresh writes at every higher
dyadic level, even when the two runs locate a higher digit at
different addresses. This applies the general control-stream
comparison to the west edge of the gate array.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split
open Clock Carrier CounterSpread
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {w v : List Inputs} {a b c d : Bool} {p j k : Nat} {x y : Row}

theorem firstTap (h : Root x) : Tap x 1 3 := by
  have r : Returns x ((3:Nat)-1:Int) 2 1 := by
    intro i l
    by_cases a : i<0
    · rw [(h.after _).blank i a,(h.after _).blank i a]
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · rw [(h.after _).high,(h.after _).high]
    · exact (leading h 2).1.trans (leading h 1).1.symm
    exact (leading h 1).2.trans (leading h 0).2.symm
  obtain ⟨m,g⟩ := h.clocks (p:=1) (by decide)
  have e : m=3 := g.found (by decide) r (by
    change ray x (3+1) 3≠ray x 3 3
    rw [alternates h 3 (by decide)]
    simp)
  rwa [e] at g

theorem distinct (h : (a && b)≠(c && d)) (w v : List Inputs) :
    Opposite (row w a b) (row v c d) 3 2 := by
  intro t l
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  induction n with
  | zero => rw [(computed w a b).2,(computed v c d).2];exact h
  | succ n ih =>
    rw [←Nat.add_assoc,alternates (rooted w a b) _ (by omega),
      alternates (rooted v c d) _ (by omega)]
    simpa using ih (by omega)

def Writes (x y : Row) (p : Nat) :=
  ∃ j k,Tap x p j ∧ Tap y p k ∧
    Recurs x y p j k (max 2 (max ((j-1)*p) ((k-1)*p)))

theorem every (h : (a && b)≠(c && d)) (w v : List Inputs)
    (e : 2 ∣ p) (l : 0<p) : Writes (row w a b) (row v c d) p := by
  have u := rooted w a b
  have z := rooted v c d
  obtain ⟨j,f⟩ := u.clocks l
  obtain ⟨k,g⟩ := z.clocks l
  have b := (firstTap u).before f e
  exact ⟨j,k,f,g,actual u z f g l (distinct h w v) (by omega)⟩

theorem upper (h : (a && b)≠(c && d)) (w v : List Inputs) (n : Nat) :
    Writes (row w a b) (row v c d) (2^(n+1)) := by
  refine every h w v ?_ (Nat.two_pow_pos _)
  exact ⟨2^n,by rw [Nat.pow_succ,Nat.mul_comm]⟩

theorem enabled (w : List Inputs) (n : Nat) :
    let x := seed (data (word w false true))
    let y := seed (data (word w true true))
    run y 1=Stream.flip (run x 1) (ArrayGate.origin w.length+1) ∧
    Writes (row w false true) (row w true true) (2^(n+1)) := by
  have l : (word w false true).set w.length (gate false true).toggle=word w true true := by
    unfold word
    induction w with
    | nil => rfl
    | cons p w ih =>
      rw [List.length_cons,List.cons_append,List.set_cons_succ,List.cons_append,ih]
  have h := sole (last w false true) rfl
  rw [l] at h
  exact ⟨h,upper (by decide) w w n⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split
