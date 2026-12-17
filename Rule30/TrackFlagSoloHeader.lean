import Rule30.TrackFlagSoloClose

/-! The first seven seed cells are 1010010 in both interpreters.
Reversing two ticks from these seven cells and three western zeroes
forces a high on ray −3. Only four unknown boundary bits remain.
The trinary predecessor pattern carries that high to the opening. -/
namespace Rule30.TrackPairRead.Solo
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (panel)
open Ruler (frame)
open TrackFlag.Glide (Starts preface lead)
open TrackFlag.Walk (bit combine)
open TrackFlag.Walk.Feed (valid date wins)
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 7000

def Stamp (p : CTS.Program) := Single.Begins p ∧
    (panel p).e.seed 3=false ∧ (panel p).e.seed 4=false ∧
    (panel p).e.seed 5=true ∧ (panel p).e.seed 6=false

variable {p : CTS.Program} {w : Word} {e : Nat}

theorem seventh (h : Starts p) : (panel p).e.seed 6=false := by
  obtain ⟨i,e,r⟩ := h
  have a := Queue.enough p i
  rw [r] at a
  have b : 5≤(Queue.signals preface).log2 := (Nat.le_log2 (by decide)).mpr (by decide)
  have l : 5<Queue.width p := by omega
  have c : 5<(Queue.data p).length := by
    rw [Queue.length]
    exact Nat.lt_of_lt_of_le l (Nat.le_mul_of_pos_right _ p.positive)
  change HeadSplit.header (Queue.data p).length (Watched.pack (Queue.data p)) (↑(5:Nat)+1)=_
  rw [HeadSplit.header,if_neg (by omega),if_pos (by omega),Int.add_sub_cancel,Int.toNat_ofNat,
    Watched.pack_bit]
  have f := Queue.cell p i 5 l
  rw [e,Nat.mul_zero,Nat.zero_add,r] at f
  exact f

theorem stamp (h : Starts p) : Stamp p :=
  ⟨Single.begins h,lead h 2 (by decide),lead h 3 (by decide),lead h 4 (by decide),seventh h⟩

theorem table (b10 b11 a12 a13 : Bool) :
    let b9 := localRule false b10 b11
    let b8 := localRule true b9 b10
    let b7 := localRule false b8 b9
    let b6 := localRule false b7 b8
    let b5 := localRule true b6 b7
    let b4 := localRule false b5 b6
    let b3 := localRule true b4 b5
    let b2 := localRule false b3 b4
    let b1 := localRule false b2 b3
    let b0 := localRule false b1 b2
    let a11 := localRule b11 a12 a13
    let a10 := localRule b10 a11 a12
    let a9 := localRule b9 a10 a11
    let a8 := localRule b8 a9 a10
    let a7 := localRule b7 a8 a9
    let a6 := localRule b6 a7 a8
    let a5 := localRule b5 a6 a7
    let a4 := localRule b4 a5 a6
    let a3 := localRule b3 a4 a5
    let a2 := localRule b2 a3 a4
    let a1 := localRule b1 a2 a3
    let a0 := localRule b0 a1 a2
    a0=true := by
  decide +revert +kernel

theorem reversed (x : Row) (t : Nat)
    (h0 : bit x t (-3) 2 0=false)
    (h1 : bit x t (-3) 2 1=false)
    (h2 : bit x t (-3) 2 2=false)
    (h3 : bit x t (-3) 2 3=true)
    (h4 : bit x t (-3) 2 4=false)
    (h5 : bit x t (-3) 2 5=true)
    (h6 : bit x t (-3) 2 6=false)
    (h7 : bit x t (-3) 2 7=false)
    (h8 : bit x t (-3) 2 8=true)
    (h9 : bit x t (-3) 2 9=false)
    : bit x t (-3) 0 0=true := by
  have b9 := combine x t (-3) 1 9 h9 rfl rfl
  have b8 := combine x t (-3) 1 8 h8 b9 rfl
  have b7 := combine x t (-3) 1 7 h7 b8 b9
  have b6 := combine x t (-3) 1 6 h6 b7 b8
  have b5 := combine x t (-3) 1 5 h5 b6 b7
  have b4 := combine x t (-3) 1 4 h4 b5 b6
  have b3 := combine x t (-3) 1 3 h3 b4 b5
  have b2 := combine x t (-3) 1 2 h2 b3 b4
  have b1 := combine x t (-3) 1 1 h1 b2 b3
  have b0 := combine x t (-3) 1 0 h0 b1 b2
  have a11 := combine x t (-3) 0 11 rfl rfl rfl
  have a10 := combine x t (-3) 0 10 rfl a11 rfl
  have a9 := combine x t (-3) 0 9 b9 a10 a11
  have a8 := combine x t (-3) 0 8 b8 a9 a10
  have a7 := combine x t (-3) 0 7 b7 a8 a9
  have a6 := combine x t (-3) 0 6 b6 a7 a8
  have a5 := combine x t (-3) 0 5 b5 a6 a7
  have a4 := combine x t (-3) 0 4 b4 a5 a6
  have a3 := combine x t (-3) 0 3 b3 a4 a5
  have a2 := combine x t (-3) 0 2 b2 a3 a4
  have a1 := combine x t (-3) 0 1 b1 a2 a3
  have a0 := combine x t (-3) 0 0 b0 a1 a2
  exact a0.trans (table (bit x t (-3) 1 10) (bit x t (-3) 1 11)
    (bit x t (-3) 0 12) (bit x t (-3) 0 13))

theorem fixed (a : Stamp p) (g : valid p e) (h : wins w e) :
    tape p w e (-3)=true := by
  have d := room p e
  let z := (Queue.code p).row w
  have r (j : Nat) : bit z (date p e-3) (-3) 2 j=(panel p).e.seed (-3+↑j) := by
    rw [TrackFlag.Walk.bit,show date p e-3+2=date p e-1 by omega]
    exact seed g h _ (by unfold ray depth span;omega)
  apply reversed z (date p e-3)
  all_goals rw [r]
  · exact TrackFlag.Walk.west p _ (by decide)
  · exact TrackFlag.Walk.west p _ (by decide)
  · exact TrackFlag.Walk.west p _ (by decide)
  · exact TrackFlag.Walk.origin p
  · exact a.1.1
  · exact a.1.2
  · exact a.2.1
  · exact a.2.2.1
  · exact a.2.2.2.1
  · exact a.2.2.2.2

theorem detected (a : Stamp p) (w : Word) (t : Nat) :
    Single.Reader.hit (view p ((Queue.code p).row w)) t=true ↔
    ∃e,TrackFlag.Slate.matchAt (TrackFlag.Glide.P p) w e ∧ t=finish p e+3 := by
  rw [Single.Reader.atTick]
  constructor
  · rintro ⟨l,h⟩
    obtain ⟨d,g,z,_,u⟩ := exact a.1 h
    exact ⟨d,⟨g,z⟩,by omega⟩
  rintro ⟨d,⟨g,z⟩,rfl⟩
  exact accepts a.1 g z (aligned a.1 g z (fixed a g z))

end Rule30.TrackPairRead.Solo
