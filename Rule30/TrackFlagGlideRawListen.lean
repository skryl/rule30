import Rule30.TrackFlagGlideRawKeep

/-! The clockless detector. Hold one Boolean register in addition to
the preceding view. A unique velocity of −2 arms the detector, −1
cancels, and +1 reports if armed and disarms it. Every other view has
no effect. The path is the only component with access to time. -/
namespace Rule30.TrackFlag.Glide.Raw
open Rotor.Front.Pair.Compass
open TrackPairRead
open TrackPairRead.Serial
open DoubleRelay.Bobbin.Track
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2100000

def remember (f : Nat → Option Int) : Nat → Bool
  | 0 => false
  | t+1 => if (f t).isSome then decide (f t=some (-2)) else remember f t

def rings (f : Nat → Option Int) (t : Nat) :=
  remember f t && decide (f t=some 1)

variable {p : CTS.Program} {w : Word} {t u r : Nat}

theorem signed (h : picked p ((Queue.code p).row w) u=true) :
    message p ((Queue.code p).row w) (P p*u)=some ((1:Int)-↑(drop p (P p*u))) := by
  rw [picked,Option.isSome_iff_exists] at h
  obtain ⟨r,h⟩ := h
  obtain ⟨e,d,v⟩ := event h
  rw [h,←stepAt v,(sound v.positive h).2.2]

theorem signsAt (h : picked p ((Queue.code p).row w) u=true) :
    let f := message p ((Queue.code p).row w) (P p*u)
    decide (f=some (-2))=decide (u%3=0) ∧ decide (f=some 1)=decide (u%3=2) := by
  simp only [signed h,drop,Nat.mul_div_cancel_left _ (pos p),Option.some.injEq]
  split
  · rename_i a
    rw [a]
    decide
  split
  · rename_i a
    rw [a]
    decide
  rw [show u%3=2 by omega]
  decide

theorem between (p : CTS.Program) (w : Word) (u : Nat) (l : r<P p) :
    remember (message p ((Queue.code p).row w)) (P p*u+r+1)=
    remember (message p ((Queue.code p).row w)) (P p*u+1) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [remember]
    split
    · rename_i y
      obtain ⟨a,v⟩ := Option.isSome_iff_exists.mp y
      obtain ⟨e,d,f⟩ := event v
      obtain ⟨n,z⟩ := f.strobe
      by_cases g : n≤u
      · have := Nat.mul_le_mul_left (P p) g
        omega
      have h := Nat.mul_le_mul_left (P p) (show u+1≤n by omega)
      rw [Nat.mul_add,Nat.mul_one] at h
      omega
    exact ih (by omega)

theorem recall (p : CTS.Program) (w : Word) (u : Nat) :
    remember (message p ((Queue.code p).row w)) (P p*u)=
    armed (picked p ((Queue.code p).row w)) u := by
  induction u with
  | zero => simp [remember,armed]
  | succ u ih =>
    have y := pos p
    rw [Nat.mul_add,Nat.mul_one,show P p*u+P p=P p*u+(P p-1)+1 by omega,
      between p w u (by omega),remember,armed,ih]
    cases h : picked p ((Queue.code p).row w) u with
    | false => simp only [picked] at h;simp [h]
    | true =>
      have m := (signsAt h).1
      simp only [picked] at h
      rw [h,m]

theorem same (b : Starts p) (w : Word) (u : Nat) :
    rings (message p ((Queue.code p).row w)) (P p*u)=
    fires (signal p ((Queue.code p).row w)) u := by
  rw [←sameReports b,rings,recall,fires]
  cases h : picked p ((Queue.code p).row w) u with
  | false =>
    have f : message p ((Queue.code p).row w) (P p*u)≠some 1 := by
      intro g
      simp [picked,g] at h
    simp [f]
  | true => rw [(signsAt h).2,Bool.and_true]

theorem result (b : Starts p) (w : Word) (cut : Nat) :
    (∃t,cut<t ∧ rings (message p ((Queue.code p).row w)) t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,r,h⟩
    have g := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2
    obtain ⟨e,d,v⟩ := event g
    obtain ⟨u,rfl⟩ := v.strobe
    rw [same b] at h
    refine (resultAt p w 0).mp ⟨u,?_,h⟩
    cases u with
    | zero => rw [Nat.mul_zero] at r;omega
    | succ u => omega
  intro g
  obtain ⟨u,l,h⟩ := (resultAt p w cut).mpr g
  exact ⟨P p*u,Nat.lt_of_lt_of_le l (Nat.le_mul_of_pos_left _ (pos p)),by rwa [same b]⟩

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    (∃t,cut<t ∧ rings (message Fixed.source x) t=true) ↔ Two.CM.Terminates p s :=
  (result (firstRule Fixed.P) _ cut).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twinCM (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ rings (message Twin.Fixed.program x) t=true) ↔ Two.CM.Terminates p s :=
  (result (firstRule Twin.Fixed.P) _ cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackFlag.Glide.Raw
