import Rule30.TrackSpoolSwitchTurn

/-! Move only the addresses selected by the first high phase
to the front of the board, in order. Leave constant highs in
their former positions. Every input bit occurs once, and every
input of a given length has the same control, pitch and padding. -/
namespace Rule30.TrackSpool.Switch
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1600000

def rank (h i : Nat) := i/2^h/4
def active (h t i : Nat) := decide (rank h i<count t ∧ pick h (rank h i)=i)
def address (h t i : Nat) := if active h t i then rank h i else count t+i
def reserve (h t : Nat) (w : Word) :=
  List.ofFn fun i : Fin (full h t) => if active h t i then true else input w i
def data (h t : Nat) (w : Word) := select h t w ++ reserve h t w
def laneBits (h t : Nat) (w : Word) := phase t :: data h t w
def board (z : Int) (r h t : Nat) (w : Word) : Row := fun i =>
  if i≤z then (Cross.ribbon r (laneBits h t w))[(z-i).toNat]?.getD (Pulse.base z i)
  else Pulse.base z i
def lanes (h t : Nat) := count t+full h t+1
def span (r h t : Nat) := Cross.pitch r*lanes h t
def atLane (z : Int) (r j : Nat) := z-↑(Cross.pitch r*j)
def position (z : Int) (r h t i : Nat) :=
  Cross.start (atLane z r (address h t i+1)) r-2

variable {z : Int} {i j h t r e s : Nat} {w bs : Word} {p b : Bool} {x : Row}

theorem selected (h : Nat) (a : j<count t) :
    rank h (pick h j)=j ∧ active h t (pick h j)=true := by
  have g : rank h (pick h j)=j := by
    rw [rank,pick,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)];omega
  exact ⟨g,by rw [active,g,decide_eq_true (by exact ⟨a,rfl⟩)]⟩

theorem literal (w : Word) (a : i<full h t) :
    (data h t w)[address h t i]?=some (input w i) := by
  rw [data,address]
  split
  · rename_i l
    obtain ⟨f,g⟩ := of_decide_eq_true l
    rw [List.getElem?_append_left (by rw [select,List.length_ofFn];exact f),
      select,List.getElem?_ofFn,dif_pos f,g]
  rename_i l
  rw [List.getElem?_append_right (by rw [select,List.length_ofFn];omega),
    select,List.length_ofFn,Nat.add_sub_cancel_left,reserve,List.getElem?_ofFn,dif_pos a,
    if_neg l]

theorem size (h t : Nat) (w : Word) : (laneBits h t w).length=lanes h t := by
  simp [laneBits,data,select,reserve,lanes]

theorem east (z : Int) (r h t : Nat) (w : Word) : Front.East (board z r h t w) z := by
  intro i l
  rw [board,if_neg (by omega)]

theorem west (w : Word) {i : Int} (a : i≤z-↑(span r h t)) :
    board z r h t w i=Pulse.base z i := by
  have g : (Cross.ribbon r (laneBits h t w)).length=span r h t := by
    rw [Cross.measure,size];rfl
  rw [board,if_pos (by omega),List.getElem?_eq_none (by omega)];rfl

theorem fits (z : Int) (r h t : Nat) (w : Word) :
    Cross.Fits (board z r h t w) z r (laneBits h t w) := by
  apply Cross.see
  intro j l
  rw [Cross.raw,run,Int.natCast_zero,Int.add_zero,board,if_pos (by omega),
    show (z-(z-↑j)).toNat=j by omega,List.getElem?_eq_getElem l];rfl

theorem live (z : Int) (w : Word) (a : span r h t≤e) :
    Cross.Live (board z r h t w) (Cross.time e) z true r (laneBits h t w) :=
  Cross.activate (east _ _ _ _ _) (fits _ _ _ _ _) (by rw [size];exact a)

theorem down (z : Int) (r j : Nat) :
    atLane z r (j+1)=atLane (Cross.lower z r) r j := by
  rw [atLane,atLane,Nat.mul_succ,Int.natCast_add,Cross.lower];omega

theorem original (f : Cross.Fits x z r bs) (a : bs[j]?=some b) :
    x (Cross.start (atLane z r j) r-2)=b := by
  induction bs generalizing j z with
  | nil => contradiction
  | cons c bs ih =>
    obtain ⟨g,u⟩ := Cross.split _ f
    cases j
    · have q := Cross.look x 0 z (Cross.pitch r) (Cross.jump r+2)
        (by unfold Cross.pitch Cross.jump;omega)
      rw [g,Cross.sourceBit _ _ _ (by unfold Cross.jump;omega)
        (by unfold Cross.pitch Cross.jump;omega),if_pos rfl,Cross.raw,run,
        Int.natCast_zero,Int.add_zero] at q
      rw [atLane,Nat.mul_zero,Int.natCast_zero,Int.sub_zero,Cross.start,
        show z-↑(Cross.jump r)-2=z-↑(Cross.jump r+2:Nat) by omega,←Option.some.inj q]
      simpa using a
    rw [down]
    exact ih u a

theorem site (z : Int) (r : Nat) (w : Word) (a : i<full h t) :
    board z r h t w (position z r h t i)=input w i :=
  original (fits _ _ _ _ _) (show (laneBits h t w)[address h t i+1]?=some (input w i) from
    literal w a)

end Rule30.TrackSpool.Switch
