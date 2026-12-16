import Rule30.ForwardLoomBeamInput

/-! Single-cell command, enable and write contacts at each
station. The delayed change at a real generated record affects
the subsequent literal head and enable contacts at the receiver. -/
namespace Rule30.ForwardLoom.Beam.Tag
open HiddenTile.Holly.Home.Nine
open HiddenTile.Holly.Home.Nine.Seven (Tap raw sample)
open HiddenTile.Ivy.Fifo (line)
open Selvedge.Tag (amount data point)
open Bobbin (stride program entry choice track code span pads Bounds seen)

def setup (d m : Nat) (b : Bool) (w p : Nat) :=
  if b then board d m true w p else field d m w p
def observe (x : Row) (w p r k : Nat) := seen (copy x w p r) (point k)

variable {d m l w p r k : Nat}

theorem tap (d : Nat) (b : Bool) (q : r≤p) (a : k<m) (e : point k+1857≤w)
    (u : Tap) (h : Bounds u) :
    observe (setup d m b w p) w p r k u=sample (code (track d (choice b) k)) u := by
  rw [←Selvedge.Tag.capture _ _ a _ h,raw,←run_add]
  have l : ↑(point k+(952+u.1):Nat)-↑w≤ -784+u.2 := by unfold Bounds at h;omega
  cases b
  · have z := copyAt q d m w _ l
    rw [viewAt] at z
    exact z
  exact transfer (bounded d m true) q l

theorem contacts (d : Nat) (b : Bool) (q : r≤p) (a : k<m) (e : point k+1857≤w)
    (i j : Fin 5) :
    let z := observe (setup d m b w p) w p r k
    let f := Bobbin.final d k
    let u := z (Bobbin.readAt f i)
    u=Bobbin.tip (line Bobbin.source (Bobbin.seed d (choice b)) (5*k+i.val)) ∧
    z (Bobbin.strobeAt f i)=u ∧
    z (Bobbin.writeAt f i j)=(Bobbin.payload u i)[j.val]?.getD false := by
  dsimp only
  rw [tap _ _ q a e _ (Bobbin.bounds _ _).1,tap _ _ q a e _ (Bobbin.bounds _ _).2.1,
    tap _ _ q a e _ ((Bobbin.bounds _ _).2.2 j),(Bobbin.inputs _ _ _).1,
    (Bobbin.inputs _ _ _).2,Bobbin.outputs,Bobbin.reading]
  exact ⟨rfl,rfl,rfl⟩

theorem after (a : l≤pads d) (q : r≤p) (b : age d l≤k) (c : k<m)
    (e : point k+1857≤w) (u : Tap) (h : Bounds u) :
    seen (test d m l w p r) (arrive w p (point k)) u=sample (code (track d .w k)) u := by
  have v : visit d l≤2+7*k := by unfold visit;omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le v
  have z := (turns a (Nat.lt_of_le_of_lt b c)).2.shift j (by
    have := Selvedge.fits (amount m);unfold amount at this ⊢;omega)
  have f : 2+7*k<amount m := by unfold amount;omega
  rw [Suffix,←hj,show Selvedge.count (amount m)-(2+7*k)=
    Selvedge.count (amount m)-(2+7*k+1)+1 by have := Selvedge.fits (amount m);omega,
    Selvedge.roll,Selvedge.kept _ _ _ _ (by omega),Selvedge.quiet,if_pos f,
    Bobbin.runAfter,Bobbin.computed,Bobbin.complete,Bobbin.probe] at z
  have g := Bobbin.capture z u h
  rw [raw,←run_add] at g
  have s : point k=writeAt d l+period*j := by
    rw [time]
    unfold Selvedge.Tag.point stride period
    omega
  rw [seen,test,show arrive w p (point k)+(952+u.1)=
      arrive w p (writeAt d l)+(period*j+(952+u.1)) by rw [s];unfold arrive;omega,
    later (bounded d m true) q _ _ (by unfold Bounds at h;omega)]
  exact g

theorem used (a : l≤pads d) (q : r≤p) (c : age d (pads d)<m)
    (e : writeAt d (pads d)+1857≤w) :
    let k := age d (pads d)
    let x := observe (setup d m true w p) w p 0 k
    let z := seen (test d m l w p r) (arrive w p (point k))
    x (Bobbin.readAt true 3)=false ∧ x (Bobbin.strobeAt true 3)=false ∧
    z (Bobbin.readAt true 3)=true ∧ z (Bobbin.strobeAt true 3)=true := by
  dsimp only
  have t : age d l≤age d (pads d) := by unfold age;omega
  have z : track d .w (age d (pads d))=.z := by
    rw [age,Bobbin.lap,Bobbin.early (by decide) (by unfold span;omega)];rfl
  have y : track d (choice true) (age d (pads d))=.y := by
    rw [age,Bobbin.lap,Bobbin.early (by decide) (by unfold span;omega)];rfl
  rw [tap d true (Nat.zero_le p) c e _ (Bobbin.bounds _ _).1,
    tap d true (Nat.zero_le p) c e _ (Bobbin.bounds _ _).2.1,
    after a q t c e _ (Bobbin.bounds _ _).1,after a q t c e _ (Bobbin.bounds _ _).2.1,
    (Bobbin.inputs _ _ _).1,(Bobbin.inputs _ _ _).2,
    (Bobbin.inputs _ _ _).1,(Bobbin.inputs _ _ _).2,y,z]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Rule30.ForwardLoom.Beam.Tag
