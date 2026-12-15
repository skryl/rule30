import Rule30.ForwardLoomToggleCode

/-! On an exact coincidence, changing just the earlier generated
head prevents every report. The diagnostic is a separate evolution
starting at that promotion. -/
namespace Rule30.ForwardLoom.Toggle
open Rotor.Front.Pair.Compass.Queue.Flare
open Relay (depth tape after)
open Memory (raw)

def channel (m j : Nat) := 8*depth m+11*j
def tap (m j : Nat) := site (channel m j)+39
def leftTime (m j : Nat) := 177+26*channel m j
def promotion (m j : Nat) := run (line m true j j) (depth m+12)

theorem forwardBoard (m j : Nat) :
    run (east (raw m true) j) (depth m)=Relay.board (channel m j) (after m true) := by
  rw [moving,raw,Relay.arrivalRow]
  funext i
  simp only [east,Relay.board,Rounds.install]
  rw [show i-143*↑j-site (8*depth m)=i-site (channel m j) by dsimp [site,channel];omega]
  split <;> split <;> first | rfl | dsimp [site,channel] at *;omega

theorem earlyBits (m : Nat) (b : Bool) (j k u : Nat) (a : u≤depth m+12)
    (i : Int) (hi : -134≤i) :
    run (line m b j k) u (i+143*↑j)=run (raw m b) u i := by
  rw [line,above _ _ _ _ (by dsimp [ray,due];omega),moving,east,Int.add_sub_cancel]

theorem edge (m : Nat) (b : Bool) (j k : Nat) :
    run (line m b j k) (depth m+11) (tap m j-1)=true ∧
    run (line m b j k) (depth m+12) (tap m j)=false := by
  rw [show tap m j-1=47+104*↑(depth m)+143*↑j by dsimp [tap,channel,site];omega,
    show tap m j=48+104*↑(depth m)+143*↑j by dsimp [tap,channel,site];omega,
    earlyBits _ _ _ _ _ (by omega) _ (by omega),earlyBits _ _ _ _ _ (by omega) _ (by omega)]
  cases b
  · exact ⟨(Relay.rejected m).1,(Relay.rejected m).2.1⟩
  exact Relay.physical _

theorem installed (m j : Nat) :
    promotion m j=join (run (Relay.board (channel m j) (after m true)) 12) (leftTime m j) := by
  have a := field (movingArmed (Memory.top m true) j) (synchronized m j j) (transitTime m j).2
  rw [promotion,line,countdown (by dsimp [due];omega) (fun t ht => a t (by dsimp [due];omega)),
    run_add,forwardBoard,show due (depth m) j-(depth m+12)=leftTime m j by
      dsimp [due,leftTime,channel];omega]

private def ref := 0x370093e9f4fc78

theorem altered (m j : Nat) :
    Copy.flip (promotion m j) (tap m j)=
    join (run (Rounds.install (channel m j) ref) 1) (leftTime m j) := by
  rw [installed,tap]
  have swap (x : Row) :
      Copy.flip (join x (leftTime m j)) (site (channel m j)+39)=
        join (Copy.flip x (site (channel m j)+39)) (leftTime m j) := by
    funext i
    simp only [Copy.flip,join]
    split <;> split <;> first | rfl | dsimp [ray,site] at *;omega
  rw [swap]
  exact congrArg (fun x => join x (leftTime m j)) (Relay.predecessor (channel m j) m)

theorem diagnostic (m j : Nat) : ¬rings (Copy.flip (promotion m j) (tap m j)) := by
  have h := Rounds.armed (channel m j) (y:=ref) (by decide)
  rw [altered]
  apply late h (by dsimp [channel,depth];omega)
  · dsimp [aligned,leftTime]
    omega
  intro s hs
  cases s with
  | zero => exact h.1.quiet (by dsimp [site];omega) (by dsimp [site];omega)
  | succ s =>
    rw [Nat.add_comm,run_add]
    have e : run (Rounds.install (channel m j) ref) 1=Relay.edited (channel m j) m :=
      (Relay.predecessor _ _).symm
    rw [e]
    exact (Relay.difference _ _).2.2 _ (by dsimp [leftTime] at hs;omega)

end Rule30.ForwardLoom.Toggle
