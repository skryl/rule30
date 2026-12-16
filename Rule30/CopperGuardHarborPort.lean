import Rule30.CopperGuardHarborCheck

/-! The internal twenty-tick gate. Compare the western prefix
through site 47 with a reference. Only the neighboring site 48
can spoil a comparison. On a successful pass even the entire
western prefix is restored. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}

open Quick.Decade (row round)
namespace Port
variable {y : Row} {v k i : Nat}


def reference : Nat := 0x45553341f35fb173
def core : Nat := 0x3341f35fb173
def picture (t : Nat) := run (row reference) t
def guide (t : Nat) := (0xff32e:Nat).testBit (t%20)
def request (t : Nat) := (0x880:Nat).testBit t
def Slot (x : Row) (t : Nat) := ∀i≤47,x i=picture t i
def Ready (x : Row) := Slot x 0

theorem agree (a : Cap x 0 0) (b : Cap y 0 0)
    (u : word x 1 47=word y 1 47) (j : Int) (l : j≤47) : x j=y j := by
  by_cases r : j≤0
  · rw [a _ r,b _ r]
  obtain ⟨i,rfl⟩ : ∃i : Nat,j=1+↑i := ⟨(j-1).toNat,by omega⟩
  rw [←word_bit x 1 (show i<47 by omega),u,word_bit _ _ (by omega)]

theorem begin (h : Cap x 0 0) (q : word x 1 47=core) : Ready x := by
  apply agree h (load (z:=reference) (by decide)).1
  rw [pack,q]
  decide +kernel

theorem pictureReturns : Ready (picture 20) := by
  rw [picture,show 20=10*2 by decide,Quick.Decade.full (valid (by decide : reference%4=3))]
  apply begin (load (by decide +kernel)).1
  rw [pack]
  decide +kernel

theorem Slot.home (h : Slot x 20) : Ready x :=
  fun i l => (h i l).trans (pictureReturns i l)

private theorem table : ∀j : Fin 21,
    let u := Quick.Decade.word (round reference (j.val/10)) Quick.Decade.cycle (j.val%10)
    u.testBit 46=guide j.val ∧
    (j.val<20 → guide j.val=false → u.testBit 47=request j.val) := by
  decide +kernel

theorem expected (t : Nat) (l : t≤20) :
    picture t 47=guide t ∧
    (t<20 → guide t=false → picture t 48=request t) := by
  have v : picture t=packed (ground (t%10))
      (Quick.Decade.word (round reference (t/10)) Quick.Decade.cycle (t%10)) := by
    have e := Quick.Decade.phase (valid (by decide : reference%4=3)) (t/10) (t%10) (by omega)
    rwa [show 10*(t/10)+t%10=t by omega] at e
  rw [v,show (47:Int)=1+↑(46:Nat) by decide,show (48:Int)=1+↑(47:Nat) by decide,
    Quick.Decade.east,Quick.Decade.east]
  exact table ⟨t,by omega⟩

theorem Slot.read (h : Slot x t) (l : t≤20) : x 47=guide t :=
  (h _ (by decide)).trans (expected _ l).1

theorem Slot.next (h : Slot x t) (l : t<20)
    (e : guide t=false → x 48=request t) : Slot (step x) (t+1) := by
  intro j w
  rw [show picture (t+1)=step (picture t) by rfl,step,step,h _ (by omega),h j w]
  by_cases a : j=47
  · subst j
    rw [(expected t (by omega)).1,show (47:Int)+1=48 by decide]
    cases z : guide t
    · rw [e z,(expected _ (by omega)).2 l z]
    simp [localRule]
  rw [h _ (by omega)]

theorem Slot.drop (h : Slot x t) (l : t<20)
    (u : guide t=false) (v : x 48=(!request t)) :
    step x 47≠guide (t+1) := by
  rw [←(expected (t+1) l).1,show picture (t+1)=step (picture t) by rfl,step,step,
    h _ (by decide),h 47 (by decide),(expected t (by omega)).1,u,
    show (47:Int)+1=48 by decide,v,(expected _ (by omega)).2 l u]
  cases request t <;> cases picture t (47-1) <;> decide


end Port

end Rule30.Copper.GuardHarbor
