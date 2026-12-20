import Rule30.GridRevisitPhaseDelayPair
import Rule30.HiddenFollowPairProbe

/-!
The table, stored data and probe mask occupy disjoint initial
regions or masks. Two ticks later a single cell holds each first
operand. A diagnostic change there redirects the later reads
exactly as a change of the corresponding operand at installation.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Dynamic
open HiddenFollow
open HiddenFollow.Phase
open HiddenTile (Strip)
open HiddenTile.Fir (view view_run)
open HiddenTile.Relay (put)
open Unary (Program)
open Scan (Mark)

def board (f g : Pair.Bits) (v : Program) := run (row f g v) 2
def pin (k : Nat) : Int := 16171+Pair.probe (73*k)

variable {f g : Pair.Bits} {k : Nat}

theorem masks (f g : Pair.Bits) (v : Program) (k i : Nat) (l : i<390) :
    row f g v (16187+28470*↑k+↑i)=
      (((Pair.cell false false).testBit i ^^ (f k && Pair.dataMask.testBit i)) ^^
        (g k && Pair.queryMask.testBit i)) ∧
    ¬(Pair.dataMask.testBit i && Pair.queryMask.testBit i)=true := by
  have w := (Pair.installed (space f) (space g) (fun _ => false)).2 (73*k) i l
  rw [space,space,if_pos (by omega),if_pos (by omega),show 73*k/73=k by omega] at w
  rw [row,Pair.Converter.install,if_neg (by omega),if_neg (by omega),
    show (16187:Int)+28470*↑k+↑i-(15423+748)=Pair.home (73*k)+↑i by unfold Pair.home;omega,
    w,Pair.separate]
  exact ⟨rfl,Pair.pins i⟩

theorem right (v : Program) (h : ∀i,k≤i → f i=false ∧ g i=false)
    (i : Int) (l : 16187+28470*(k:Int)≤i) :
    row f g v i=(Pair.cell false false).testBit ((i-16187)%390).toNat := by
  have t : ∀j,73*k≤j → space f j=false ∧ space g j=false := by
    intro j e
    rw [space,space]
    split
    · exact h _ (by omega)
    exact ⟨rfl,rfl⟩
  have q := (Pair.exterior (space f) (space g) (fun _ => false) 0 (73*k)
    (fun _ _ => rfl) t).2 (i-(15423+748)) (by unfold Pair.home;omega)
  rw [row,Pair.Converter.install,if_neg (by omega),if_neg (by omega),q,
    show i-(15423+748)-16=i-16187 by omega]

theorem near (f g : Pair.Bits) (v : Program) (i : Int) (l : 16189≤i) :
    board f g v i=Pair.board (space f) (space g) (fun _ => false) (i-16171) := by
  rw [board,Pair.board,←show run (view (row f g v) 16171) 2 (i-16171)=run (row f g v) 2 i by
    rw [view_run,view,show (16171:Int)+(i-16171)=i by omega]]
  apply light_cone
  intro j a b
  rw [view,row,Pair.Converter.install,if_neg (by omega),if_neg (by omega),
    show (16171:Int)+j-(15423+748)=j by omega]

theorem raw (f g : Pair.Bits) (v : Program) (k : Nat) : board f g v (pin k)=f k := by
  rw [near _ _ _ _ (by unfold pin;rw [Pair.location];omega),pin,
    show (16171:Int)+Pair.probe (73*k)-16171=Pair.probe (73*k) by omega,Pair.raw,space,
    if_pos (by omega),show 73*k/73=k by omega]

theorem updated (f : Pair.Bits) (k : Nat) (d : Bool) :
    space (Pair.replace f k d)=Pair.replace (space f) (73*k) d := by
  funext i
  simp only [space,Pair.replace]
  by_cases e : i=73*k
  · rw [if_pos e,if_pos (by omega),if_pos (by omega)]
  rw [if_neg e]
  split
  · rw [if_neg (by omega)]
  rfl

theorem edit (f g : Pair.Bits) (v : Program) (k : Nat) (d : Bool) :
    put (board f g v) (pin k) d=board (Pair.replace f k d) g v := by
  funext i
  by_cases l : 16189≤i
  · have e := congrFun (Pair.edit (space f) (space g) (fun _ => false) (73*k) d) (i-16171)
    rw [put,near _ _ _ _ l,near _ _ _ _ l,updated,pin]
    simp only [show i=16171+Pair.probe (73*k) ↔ i-16171=Pair.probe (73*k) by omega]
    exact e
  rw [put,if_neg (by unfold pin;rw [Pair.location];omega)]
  symm
  apply light_cone
  intro j r b
  rw [row,row,Pair.Converter.install,Pair.Converter.install,updated]
  split
  · rfl
  split
  · rfl
  exact Pair.remote _ _ _ _ _ _ (by unfold Pair.home;omega) (by unfold Pair.home;omega)

theorem decision (f g : Pair.Bits) (v : Program) :
    Query.Signal (board f g v) ↔ ∃k,(f k && g k)=true := by
  constructor
  · rintro ⟨t,d,h⟩
    rw [board,←run_add] at h
    apply Classical.byContradiction
    intro e
    exact (quiet (fun i => Bool.eq_false_iff.mpr (fun l => e ⟨i,l⟩)) v).never (2+t) d h
  rintro ⟨k,h⟩
  obtain ⟨i,w⟩ := Pair.least h
  have u := (active w v).marked
  refine ⟨time (address i)-2,Unary.eval v true (2*address i),?_⟩
  rw [board,←run_add,Nat.add_sub_of_le (by unfold time;omega)]
  exact (u.2 _).mpr rfl

end Rule30.Grid.Revisit.PhaseCounter.Delay.Dynamic
