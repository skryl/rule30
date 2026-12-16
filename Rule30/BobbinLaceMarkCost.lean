import Rule30.BobbinLaceMarkMargin

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
open HiddenTile.Ivy.Fifo (Word line)
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
set_option Elab.async false

/-! Input cost and exact high-position states. -/
def word (u : Pairs) := u.flatMap cell ++ tailCode u.length
def input (u : Pairs) := Fifo.load (word u)
def target (u : Pairs) := u.flatMap middle ++ tail2 u.length
def generated (u : Pairs) := u.flatMap thirds ++ tail3
def survivors (u : Pairs) := u.flatMap fourths

variable (u : Pairs)

theorem sizes :
    (u.flatMap cell).length=70*u.length ∧ (u.flatMap cell).count true=30*u.length := by
  induction u with
  | nil => exact ⟨rfl,rfl⟩
  | cons x u ih =>
    rw [List.flatMap_cons,List.length_append,List.count_append,List.length_cons,
      ih.1,ih.2,(lengths x).1,(lengths x).2]
    omega

theorem encoded :
    (word u).length=90*u.length+33 ∧ (word u).count true=50*u.length+15 := by
  rw [word,List.length_append,List.count_append,(sizes u).1,(sizes u).2,
      (marginLength _).1,(marginLength _).2]
  omega

theorem raw : count 1 (u.flatMap cell)=⟨1,u.flatMap middle⟩ := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.flatMap_cons,count.append,atoms]
    simp only [ih,List.flatMap_cons,pre]

theorem transduced : count 1 (word u)=⟨4,target u⟩ := by
  rw [word,count.append,raw]
  simp only [prepare,pre,target]

theorem block2 :
    send 4 (u.flatMap middle)=⟨4,u.flatMap thirds⟩ ∧
      (children (u.flatMap middle)).length+20*errors u=110*u.length := by
  induction u with
  | nil => exact ⟨rfl,rfl⟩
  | cons x u ih =>
    rw [List.flatMap_cons,List.flatMap_cons,send.append,(wave x).1]
    refine ⟨by simp only [ih.1,pre],?_⟩
    rw [children,List.flatMap_append,List.length_append,←children,←children,errors,
      List.length_cons]
    have := (wave x).2
    omega

theorem block3 :
    send 4 (u.flatMap thirds)=⟨4,survivors u⟩ ∧
      (children (u.flatMap thirds)).length=20*u.length+15*errors u := by
  induction u with
  | nil => exact ⟨rfl,rfl⟩
  | cons x u ih =>
    rw [List.flatMap_cons,send.append,(round x).1]
    refine ⟨by simp only [ih.1,pre,survivors,List.flatMap_cons],?_⟩
    rw [children,List.flatMap_append,List.length_append,←children,←children,errors,
      List.length_cons]
    have := (round x).2
    omega

theorem turn2 : send 4 (target u)=⟨4,generated u⟩ := by
  rw [target,send.append,(block2 u).1]
  simp only [emitTail,pre,generated]

theorem turn3 : send 4 (generated u)=⟨4,survivors u⟩ := by
  rw [generated,send.append,(block3 u).1]
  simp only [clear,pre,List.append_nil]

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
