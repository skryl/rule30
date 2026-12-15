import Rule30.CompassBellCrestSwapReceiver

/-!
The arbitrary generated head words can all use a single sampling
calendar at each fixed length. The high digits agree after a common
suffix, so one cell suffices to exchange the remaining calculation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Swap
open HiddenTile
open Pulse (Word)

theorem drop (w : Word) (i : Nat) :
    Buffer.value w/2^i=Buffer.value (w.drop i) := by
  induction i generalizing w with
  | zero => simp
  | succ i ih =>
    cases w with
    | nil => simp [Buffer.value]
    | cons b w =>
      rw [Buffer.value,Nat.pow_succ',←Nat.div_div_eq_div_mul,
        show (b.toNat+2*Buffer.value w)/2=Buffer.value w by cases b <;> simp <;> omega,ih]
      rfl

theorem complement (w : Word) :
    Buffer.value w+Buffer.value (w.map Bool.not)+1=2^w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.map_cons,Buffer.value,Buffer.value,List.length_cons,Nat.pow_succ]
    cases b <;> simp <;> omega

theorem calendar (w : Word) (k i : Nat) :
    up (stream w k) i+down (stream w k) i+1=2^(w.length-i) := by
  change Buffer.value (w.map Bool.not)/2^i+Buffer.value w/2^i+1=_
  rw [drop,drop,←List.map_drop,Nat.add_comm (Buffer.value _),complement,List.length_drop]

variable {w v : Word} {i k : Nat}

theorem commonVisit (e : w.length=v.length) (k : Nat) (l : i<w.length+k+1) :
    visit (stream w k) i=visit (stream v k) i := by
  have a : i<(stream w k).h := l
  have b : i<(stream v k).h := by change i<v.length+k+1;omega
  have d : (stream w k).h=(stream v k).h := by simp [stream,e]
  have g := calendar w k i
  have q := calendar v k i
  rw [e] at g
  rw [aligns a,aligns b,slots,slots,rank,rank,d]
  omega

theorem equalTail (e : w.length=v.length) (d : w.drop i=v.drop i) (k : Nat) :
    Same (stream w k) (stream v k) i := by
  refine ⟨by simp [stream,e],?_,?_⟩
  · change Buffer.value (w.map Bool.not)/2^i=Buffer.value (v.map Bool.not)/2^i
    rw [drop,drop,←List.map_drop,←List.map_drop,d]
  change Buffer.value w/2^i=Buffer.value v/2^i
  rw [drop,drop,d]

theorem displayed (l : i<w.length) (k : Nat) :
    let a := stream w k
    a.Ready (visit a (i+1)) ∧ (a.atStep (visit a (i+1))).phase≠target.mark ∧
    (a.atStep (visit a (i+1))).tape.head?=some w[i] ∧ tap a (i+1)=w[i] := by
  dsimp only
  have p : i+1<(stream w k).h := by change i+1<w.length+k+1;omega
  obtain ⟨b,c⟩ := passes p
  rw [sampled p,value p,written l]
  exact ⟨b,c,rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Swap
