import Rule30.BobbinRelayPageReturn

/-!
One late distinguishing instruction, with as many earlier physical
rereads of the generated selector as requested. The final instruction
can ask for either polarity. Reversing any one of the address returns
is sufficient to reverse the answer, in both directions.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Pages.Delay
open HiddenTile.Holly.Home
open Quad.Command.BobbinStation.Bank
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

def series (n : Nat) (b : Bool) := fresh (List.replicate n (false,false) ++ [(b,!b)])
def row (n : Nat) (b p q : Bool) := board (series n b) p q
def date (n : Nat) (r : Bool) := stamp r (n+1)
def hit (b p q : Bool) := b ^^ (p && q)

variable {n k : Nat} {b p q r : Bool}

theorem length (n : Nat) (b : Bool) : (series n b).data.length=n+1 := by simp [series,fresh]

theorem selected (n : Nat) (b r : Bool) :
    column (series n b) r=List.replicate n false++[b ^^ r] := by
  cases r <;> simp [column,series,fresh,select,List.map_replicate]

theorem pending (l : k≤n) (b r : Bool) : total (series n b) r k=false := by
  have e : initial (series n b) r=false := by cases r <;> rfl
  rw [total,Finite.total,selected,e,List.take_append_of_le_length (by simpa using l)]
  simp [List.take_replicate,List.contains_iff_mem]

theorem final (n : Nat) (b r : Bool) : answer (series n b) r=(b ^^ r) := by
  rw [answer,Array.Source.answer,selected]
  cases b <;> cases r <;> simp [series,fresh,select]

theorem result (n : Nat) (b p q : Bool) :
    (halted (series n b) p q ↔ hit b p q=true) ∧
    (detector.eventually (row n b p q) ↔ hit b p q=true) ∧
    ((∃ t,found (row n b p q) t) ↔ hit b p q=true) := by
  rw [row,←(Pages.result _ _ _).1,←(Pages.result _ _ _).2,halts,final,hit]
  simp

theorem timing (n : Nat) (r : Bool) :
    date n r=423712+278148*n+(if r then 0 else period) := by
  unfold date stamp anchor markAt one period
  cases r <;> simp <;> omega

theorem first (h : hit b p q=true) (n : Nat) :
    let x := row n b p q
    let t := date n (p && q)
    detector.fires (run x t) ∧ found x t ∧
      ∀ u<t,¬detector.fires (run x u) ∧ ¬found x u := by
  have a : total (series n b) (p && q) (n+1)=true := by
    rw [←length n b,endValue,final]
    exact h
  have c := Pages.first (by rw [length];omega) a (fun j l => pending (by omega) _ _)
  dsimp only
  rw [row,date,(allTicks _ _ _ _).1,(allTicks _ _ _ _).2]
  refine ⟨c.1,c.1,fun t l => ?_⟩
  rw [(allTicks _ _ _ _).1,(allTicks _ _ _ _).2]
  exact ⟨c.2 _ l,c.2 _ l⟩

theorem suffix (l : k≤n) (b r : Bool) :
    true∈((series n b).data.drop k).map (select r) ↔ (b ^^ r)=true := by
  rw [List.map_drop,←column,selected,List.drop_append_of_le_length (by simpa using l)]
  cases b <;> cases r <;> simp [List.drop_replicate]

theorem cause (l : k≤n) (b p q : Bool) :
    let x := row n b p q
    let t := testTime k
    let y := redirect x k (!(p && q))
    run x 13 2562=(p && q) ∧ run x t 4653=(!run x 13 2562) ∧
      (∀j,y j≠run x t j ↔ j=4653) ∧
      (detector.eventually (run x t) ↔ hit b p q=true) ∧
      (detector.eventually y ↔ hit b p q=false) := by
  have a : k≤(series n b).data.length := by rw [length];omega
  have h := pending l b (p && q)
  refine ⟨pin _ _ _,returned a h,onlyOne a h,?_,?_⟩
  · rw [row,←ordinary a h,reads a h,suffix l]
    rfl
  rw [row,reads a h,suffix l,hit]
  cases b <;> cases (p && q) <;> decide

theorem count (n : Nat) (b p q : Bool) :
    let x := row n b p q
    ∀k≤n,run x (204061+278148*k) 4653=(!run x 13 2562) ∧
      (detector.eventually (redirect x k (!(p && q))) ↔ ¬detector.eventually x) := by
  intro x k l
  have h := cause l b p q
  rw [←testDate]
  refine ⟨h.2.1,?_⟩
  unfold x
  rw [h.2.2.2.2,(result n b p q).2.1]
  simp

end Rule30.ForwardLoom.Bobbin.Relay.Pages.Delay
