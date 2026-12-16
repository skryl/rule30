import Rule30.ForwardLoomParcelPath

/-! At tick 43 the entire pair of rows differs at site one
alone. The common remaining program has no second copy of the
choice. At tick 76 the packet contains that choice at site three. -/
namespace Rule30.ForwardLoom.Parcel
open Seam Cycle
open Watched.Control (Rail build)

def packet (b : Bool) := [false,false,false,b]

theorem first (b : Bool) (w : Word) :
    returned (run (Parcel.input b w) 16)=loop := by
  have e : Recall.Clean beginAt Parcel.initial := clean (by decide +kernel)
  rw [Parcel.input,Harvest.lane,Parcel.script,transfer,write,Cycle.combine,Cycle.combine,
    Cycle.combine,front,Cycle.combine,show 16=beginAt.length from rfl,(e.done _).eq]
  have t : tag (Watched.Control.Store.feed beginAt Parcel.initial)=[false,false,true,true] :=
    by decide +kernel
  simp only [tag,List.cons.injEq,and_true] at t
  change [false,(Watched.Control.Store.feed beginAt Parcel.initial).testBit 0,
    (Watched.Control.Store.feed beginAt Parcel.initial).testBit 1,
    (Watched.Control.Store.feed beginAt Parcel.initial).testBit 2]=loop
  rw [t.1,t.2.1,t.2.2.1]
  rfl

theorem contact (b : Bool) (w : Word) :
    let X := run (Parcel.input b w) 42
    X 0=b ∧ X 1=false ∧ X 2=false ∧ run X 1 1=b := by
  dsimp only
  rw [show 42=2*21 from rfl,(frontRoute b w).eq]
  refine ⟨rfl,firstPair.1,firstPair.2,?_⟩
  change localRule b (ahead.testBit 0) (ahead.testBit 1)=b
  rw [firstPair.1,firstPair.2]
  cases b <;> rfl

theorem lone (b : Bool) (w : Word) :
    changeOne (run (Parcel.input b w) 43)=run (Parcel.input (!b) w) 43 := by
  rw [show 43=42+1 from rfl,run_add,run_add]
  funext i
  rw [changeOne]
  split
  · subst i
    rw [(Parcel.contact b w).2.2.2,(Parcel.contact (!b) w).2.2.2]
  rw [show 42=2*21 from rfl,(frontRoute b w).eq,(frontRoute (!b) w).eq]
  let p := true::Parcel.after
  change run (Recall.line (b::p) _ ahead) 1 i=run (Recall.line ((!b)::p) _ ahead) 1 i
  have a (c : Bool) : Recall.Clean (c::p) ahead := safeBranch c
  rw [Recall.low (a b),Recall.low (a (!b)),Recall.line,Recall.line,build,build]
  split
  · rfl
  obtain ⟨j,t⟩ : ∃j : Nat,(i-1).toNat=j+1 := ⟨(i-1).toNat-1,by omega⟩
  rw [t,Watched.tick_next,Watched.tick_next]

theorem actual (b : Bool) (w : Word) :
    returned (run (Parcel.input b w) 76)=packet b := by
  rw [show 76=2*38 from rfl,(writeRoute b w).eq]
  have e : rest w 0=false := by
    unfold rest align
    cases Harvest.orientation w <;> rfl
  change [rest w 0,(data b).testBit 0,(data b).testBit 1,(data b).testBit 2]=_
  rw [e,(captured b).1,(captured b).2.1,(captured b).2.2]
  rfl

theorem revised (b : Bool) (w : Word) :
    returned (Parcel.edited b w)=packet (!b) := by
  have h := actual b w
  simp only [returned,packet,List.cons.injEq,and_true] at h
  let X := run (Parcel.input b w) 76
  change [X 0,X 1,X 2,!X 3]=_
  unfold X
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
  rfl

end Rule30.ForwardLoom.Parcel
