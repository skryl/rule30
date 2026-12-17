import Rule30.TrackFlagFreshPacket

/-! Both packet implementations accept an initial failure state.
A failed checker cannot report and follows the packet boundaries.
The next first-packet flag resets all its comparison state. -/
namespace Rule30.TrackPairRead.Fresh
open TrackFlag.Slate
open TrackFlag.Slate.Registers (Buffer image push pushed)
open Pocket (Packet unfoldPacket packPacket trim reduce short)
set_option Elab.async false
set_option maxHeartbeats 2100000

variable {p : CTS.Program} {A : Type}

def dead (s : Pipe p) : Pipe p := {s with core := {init p with ok := false}}

def forward (s : Pipe p) (b : Bool) := (reduce (feed s b).1,(feed s b).2)

def reset (s : Pipe p) (b : Bool) :=
  s.index.val=15 ∧ (2*s.value.val+b.toNat)/1024%2=1

def follows (s t : Pipe p) := s=dead t ∨ s=reduce t

theorem progress {s t : Pipe p} (g : follows s t) (b : Bool) :
    (forward s b=(dead (feed t b).1,false) ∧ ¬reset t b) ∨
      forward s b=(reduce (feed t b).1,(feed t b).2) := by
  rcases g with rfl|rfl
  · by_cases y : t.index.val<15
    · left;constructor
      · simp only [forward,reduce,feed,dead,dif_pos y,trim,Bool.false_eq_true,if_false]
      intro h;have := h.1;omega
    by_cases k : (2*t.value.val+b.toNat)/1024%2=1
    · right
      simp only [forward,feed,dead,dif_neg y,unpack,if_pos k]
    left
    refine ⟨?_,fun h => k h.2⟩
    simp only [forward,reduce,feed,dead,dif_neg y,ready,unpack,if_neg k]
    split <;> simp [trim,take,start,clean]
  exact .inr (Pocket.fed _ _)

theorem enough {s t : Pipe p} (g : follows s t) {b : Bool} (v : short (feed t b).1) :
    short (feed s b).1 := by
  rcases progress g b with ⟨k,_⟩|k
  · change short (forward s b).1
    rw [k]
    exact v
  change short (forward s b).1
  rw [k]
  exact v

structure Engine (p : CTS.Program) (A : Type) where
  start : A
  showState : A → Pipe p
  advance : A → Bool → A × Bool
  initial : showState start=dead (ready (init p))
  consistent : ∀s b,short (feed (showState s) b).1 →
    (showState (advance s b).1,(advance s b).2)=forward (showState s) b

def poison (p : CTS.Program) : Buffer p :=
  ⟨{ Registers.origin p with ok := false },0,0⟩

def solo (p : CTS.Program) : Engine p (Buffer p) where
  start := poison p
  showState := fun s => reduce (image s)
  advance := push
  initial := rfl
  consistent := by
    intro s b _
    exact (congrArg (fun z => (reduce z.1,z.2)) (pushed s b)).trans (Pocket.fed _ _).symm

def pocket (p : CTS.Program) : Engine p (Packet p) where
  start := packPacket (poison p)
  showState := fun s => reduce (image (unfoldPacket s))
  advance := fun s b =>
    let z := push (unfoldPacket s) b
    (packPacket z.1,z.2)
  initial := rfl
  consistent := by
    intro s b h
    have a := (solo p).consistent (unfoldPacket s) b h
    change (reduce (image (push (unfoldPacket s) b).1),_)=_ at a
    have v : short (image (push (unfoldPacket s) b).1) := by
      change short (reduce (image (push (unfoldPacket s) b).1))
      have t := congrArg Prod.fst a
      dsimp only at t
      rw [t]
      exact h
    have g := Pocket.pushing (s:=unfoldPacket s) (Pocket.loaded _) b
    dsimp only
    rw [Pocket.packed g v]
    exact a

end Rule30.TrackPairRead.Fresh
