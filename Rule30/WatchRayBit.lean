import Rule30.WatchRayLong

/-!
One isolated cell, at any prescribed even offset in a word and
followed by arbitrary data, can supply the next table operand.
The controller is independent of that bit and of the remaining data.
-/
namespace Rule30.Watched.Control.Motion.Vault.Ray

private theorem blank (i n : Nat) : (walk 0 n).testBit i=false := by
  induction n generalizing i with
  | zero => simp [walk]
  | succ n ih => rw [walk,hop_bit,ih,ih,ih];rfl

theorem zeros {x n : Nat} (h : x%2^(2*n)=0) (t j : Nat) (l : j+2*t<2*n) :
    (walk x t).testBit j=false := by
  rw [walked (y:=0) (k:=2*n) (by simpa using h) t j l,blank]

theorem unused {x n : Nat} (h : x%2^(2*n)=0) :
    ∀ u<n, readout x u=readout 0 u := by
  intro u hu
  rw [readout,readout,letter,letter,zeros h _ _ (by omega),zeros h _ _ (by omega),blank,blank]

theorem unmasked {x n : Nat} (h : x%2^(2*n)=0) :
    (walk x n).testBit 0=x.testBit (2*n) := by
  have f (t j : Nat) (e : j+2*t=2*n) : (walk x t).testBit j=x.testBit (2*n) := by
    induction t generalizing j with
    | zero => rw [walk,show j=2*n by omega]
    | succ t ih =>
      rw [walk,hop_bit,zeros h _ _ (by omega),zeros h _ _ (by omega),ih _ (by omega)]
      simp [localRule]
  exact f n 0 (by omega)

theorem remote {x n : Nat} (h : x%2^(2*n)=0) (p : Rail) :
    let q := prepare n false p 0
    let y := out n false x
    scan n false q x=build p y ∧
    Duet.Holds y (position (extra n false ^^ x.testBit (2*n))) := by
  obtain ⟨a,b⟩ := transfer n false p x
  rw [prepare,common (unused h)] at b
  rw [entry,input,extract,letter,unmasked h] at a
  exact ⟨b,a⟩

theorem remote_alarm {x n : Nat} (h : x%2^(2*n)=0) :
    let r := reader n false 0
    let q := r.patch 0
    Report (FeedRail.shift r.startAt (build q x)) (r.ready []+1)
      (extra n false ^^ x.testBit (2*n)) := by
  let r := reader n false 0
  have e : r.patch x=r.patch 0 := Probe.identical (unused h)
  have z := alarm_time (a:=[]) (x:=x) (k:=0) rfl (Nat.le_refl _) n false
  change Report (FeedRail.shift (0+r.startAt) (build (r.patch x) x)) (r.ready []+1)
    (reply n false x) at z
  rw [Nat.zero_add,e,reply,readout,extract,letter,unmasked h] at z
  exact z

end Rule30.Watched.Control.Motion.Vault.Ray
