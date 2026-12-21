import Rule30.BobbinLogicTailPrimeRotorCapSignal

/-!
An all-time test for a five-state program. A western patch,
determined by program length alone, leaves the report window
untouched through the cutoff. A late outcome puts a permanent
high at site zero before the report could arrive. The early
outcome contains the fixed fifteen-site word at least once.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
namespace Field.Pair.Prime.Rotor.Cap
open Ruler (frame)
open HiddenTile (Strip)
open HiddenTile.Restart (Past Bar under realized)
open Rule30.Selector.Weighted.Receiver.Live (bell)

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

variable {v : List Bool} {t : Nat} {i : Int}

def checker : Row := fun j => decide (j%2=0)
def board (v : List Bool) : Row := fun p =>
  if p < -↑(stop v.length) then under drive 0 (stop v.length) checker p else station v p

theorem west (v : List Bool) : Past (board v) (-4*↑(stop v.length)) := by
  have a : Past checker 0 := fun _ _ => rfl
  intro i h
  rw [board,if_pos (by omega)]
  exact a.underneath (j:=0) (by omega) drive (stop v.length) i (by omega)

theorem east (h : 10984+↑(Program.anchor v.length)<i) : board v i=false := by
  rw [board,if_neg (by omega),station,HiddenTile.Fir.view]
  exact Program.blank _ _ (by omega)

theorem input (u v : List Bool) (b : Bool) :
    board (u++b::v) (10984+Program.atCell (u++b::v).length u.length)=b := by
  have h : 0≤10984+Program.atCell (u++b::v).length u.length := by
    unfold Program.atCell Program.anchor Terminal.origin Program.wall
    rw [List.length_append,List.length_cons]
    omega
  rw [board,if_neg (by omega),station,HiddenTile.Fir.view,
      show ∀p:Int, -10984+(10984+p)=p from fun _ => by omega,Program.input]

theorem front (h : ↑t-↑(stop v.length)≤i) :
    Rule30.run (board v) t i=Rule30.run (station v) t i := by
  apply light_cone
  intro j l _
  exact if_neg (by omega)

theorem transparent (l : t≤stop v.length) :
    detector.fires (Rule30.run (board v) t) ↔ bell.fires (Rule30.run (Program.board v) t) := by
  rw [←word]
  constructor <;> intro h j
  · rw [←front (by change (t:Int)-↑(stop v.length)≤0+↑j.val;omega)]
    exact h j
  rw [front (by change (t:Int)-↑(stop v.length)≤0+↑j.val;omega)]
  exact h j

theorem edge (h : Program.bit v=true) (l : t<stop v.length) :
    Strip (frame (board v) t) (-↑(stop v.length)) 2 (drive t) := by
  intro j b
  rw [frame,front (by omega)]
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · rw [show -↑(stop v.length)+↑(0:Nat)+(↑t:Int)=↑t-↑(stop v.length) by omega]
    exact (follows h (by omega)).1
  rw [show -↑(stop v.length)+↑(1:Nat)+(↑t:Int)=↑t-↑(stop v.length)+1 by omega]
  exact (follows h (by omega)).2

theorem lock (h : Program.bit v=true) :
    Past (Rule30.run (board v) (stop v.length)) 1 := by
  intro j l
  by_cases b : j=0
  · rw [b,front (by omega),high h];decide
  have p := realized (t:=0) (j:=0) (d:=stop v.length) (x:=board v)
    (c:=drive) (y:=checker)
    (fun i l => if_pos (by omega)) (fun r l=>by
      rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero,Int.zero_sub]
      exact edge h l) j (by omega)
  rwa [Nat.zero_add] at p

theorem frozen (h : Program.bit v=true) (l : stop v.length≤t) :
    Rule30.run (board v) t 0=true := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  have b : Bar (Rule30.run (board v) (stop v.length)) 0 (-↑u) 0 :=
    fun j _ _ => lock h j (by omega)
  rw [Rule30.run_add]
  simpa only [Nat.zero_add] using b.move (by decide) u 0 (by omega) (by omega)

theorem never (h : Program.bit v=true) (t : Nat) :
    ¬detector.fires (Rule30.run (board v) t) := by
  intro e
  by_cases l : t≤stop v.length
  · have p := (transparent l).mp e
    exact ((Program.first v _).mpr rfl).2 _ (by
      rw [reports,h];simp only [Bool.toNat_true];unfold stop at l;omega) p
  have u : Rule30.run (board v) t 0=false := e ⟨0,by decide⟩
  exact Bool.noConfusion ((frozen h (by omega)).symm.trans u)

theorem positive (h : Program.bit v=false) :
    Program.clock v+48=stop v.length ∧
    detector.fires (Rule30.run (board v) (Program.clock v)) ∧
    ∀s<Program.clock v, ¬detector.fires (Rule30.run (board v) s) := by
  have e : Program.clock v+48=stop v.length := by
    rw [reports,h];simp only [Bool.toNat_false];unfold stop;omega
  have p := (Program.first v _).mpr rfl
  exact ⟨e,(transparent (by omega)).mpr p.1,
    fun s l g => p.2 s l ((transparent (by omega)).mp g)⟩

theorem eventually (v : List Bool) : detector.eventually (board v) ↔ Program.bit v=false := by
  constructor
  · rintro ⟨t,h⟩
    cases e : Program.bit v
    · rfl
    exact (never e t h).elim
  exact fun h => ⟨_,(positive h).2.1⟩

end Field.Pair.Prime.Rotor.Cap
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
