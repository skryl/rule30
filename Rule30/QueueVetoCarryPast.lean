import Rule30.QueueVetoCarryResult

/-! No source-dependent metadata is needed for the infinite observer.
The initial right endpoint recovers its origin. Every new tap can
be found from two snapshots already available at its first use. -/
namespace Rule30.QueueVeto.Carry
open Rotor.Front.Pair.Compass.Queue (Panel Fast.Clock)
open Rotor.Front.Pair.Compass.Queue.Flare
open TrackChime
open HiddenTile.Ivy.Fifo (Word line)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 2300000
open Penta.Veil (rank readAt cursor width)
open Penta.Veil.Boot (seek ray)
open Rekey.Universal (deck)

theorem flagsPast (i : Nat) (h : 0<i) : 2^(ray i)<seek i := by
  have b : 8≤8^i := Nat.pow_le_pow_right (by decide : 0<8) (show 1≤i by omega)
  have e := Penta.Veil.lengths i
  rw [Penta.Veil.Boot.size,seek]
  omega

theorem headsPast (p : CTS.Program) (c : Fast.Clock) (w : Word)
    (keys : Reader.Loaded c w) (flags : Reader.Flags c w.length)
    (k : Nat) (h : line p w k≠[]) :
    2^(rank k)<readAt (Reader.walk p c (w.length+k)) := by
  obtain ⟨u,b⟩ := Reader.schedule p c w keys k (Penta.Veil.earlier_live p w k h)
  obtain ⟨d,v,e⟩ := List.exists_cons_of_ne_nil h
  rw [e] at u b
  let M := Reader.mask c w.length
  have l : 2≤Penta.Veil.digit (w.length-k) (Penta.Veil.drop M k) d := by
    unfold Penta.Veil.digit
    split
    · split <;> decide
    decide
  have a : 2≤Penta.Veil.face w.length k M (d::v)/8^k := by
    rw [Penta.Veil.uncover,Penta.Veil.paint]
    omega
  have z := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<8))).mp a
  have pos : 0<8^k := Nat.pow_pos (by decide)
  rw [readAt,(Reader.runs p c w keys flags k h).1,b,
    (Penta.Veil.parse _ _ _ _ u.1).1,Penta.Veil.scale]
  unfold M at z
  omega

theorem writesPast (p : CTS.Program) (c : Fast.Clock) (w : Word)
    (keys : Reader.Loaded c w) (flags : Reader.Flags c w.length)
    (k i : Nat) (h : line p w k≠[]) :
    let u := Reader.walk p c (w.length+k)
    i<(Reader.write p c u).length →
      2^(rank (width u+i))<Penta.Veil.due w.length (width u) (Reader.write p c u).length := by
  intro u b
  apply earlier _ _ _ _ _ b
  have a := Reader.command p c w keys flags k h
  dsimp only [u]
  rw [a.2.2.1]
  exact (Reader.schedule p c w keys k (Penta.Veil.earlier_live p w k h)).1.1

theorem low (q : Panel) (e : q.e.site=0) (j : Nat) : q.tap j≤2 := by
  have z := q.below j
  have a := q.positions
  have b := (q.order (Nat.zero_le _)).2.2.2.2.2
  change q.w+2*↑(0:Nat)+1<_ at b
  omega

theorem lastFixed (p : CTS.Program) (w : Word) (k r : Nat)
    (q : Panel) (clk : 2∣q.P) (site : q.e.site=0)
    (dark : ∀i>2,q.e.seed i=false) (high : q.e.seed 2=true) :
    let z := Rekey.offset p q w (Penta.Veil.Boot.seed q w) k r
    Rightmost (Rekey.station p q w k r) (fun _ => false) (2+z) := by
  let s := Penta.Veil.Boot.seed q w
  let z := Rekey.offset p q w s k r
  have eq (j : Int) (a : 2≤j) :
      Rekey.station p q w k r (j+z)=Rekey.lead q s j := by
    have g := Rekey.right p q w s k r clk j (Int.le_trans (low q site _) a) 0
    simp only [Int.natCast_zero,Int.add_zero] at g
    exact g
  have f := Rotor.Front.Pair.Compass.Pulse.dark dark (q.P*s)
  refine ⟨?_,?_⟩
  · rw [eq 2 (by decide),Rekey.lead,f.1,high]
    exact fun z => Bool.noConfusion z
  intro i h
  change 2+z<i at h
  obtain ⟨j,a,rfl⟩ : ∃j : Int,2<j ∧ i=j+z := ⟨i-z,by omega,by omega⟩
  exact (eq j (by omega)).trans (f.2 j a)

theorem endpoint (p : CTS.Program) (w : Word) (k r : Nat) :
    let z := Rekey.offset p deck w (Penta.Veil.Boot.seed deck w) k r
    Rightmost (Rekey.station p deck w k r) (fun _ => false) (2+z) :=
  lastFixed p w k r deck Rekey.Universal.clock rfl (HeadSplit.above 1 0) rfl

end Rule30.QueueVeto.Carry
