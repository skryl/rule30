import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateStationReset

/-!
One pair of fixed periodic tails for all three stationary installations.
The first two input bits select an installation. The third selects its
operand when present. The remaining length specifies the lap.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate.Station.Common
open HiddenTile.Restart (Past)
open HiddenFollow.Phase.Rest (body)
set_option maxHeartbeats 2600000
set_option maxRecDepth 4800

inductive Run
  | ordinary (p : Profile) (b : Bool)
  | diagnostic

def Run.profile : Run → Profile
  | .ordinary p _ => p
  | .diagnostic => .borrow

def Run.margin : Run → Nat
  | .ordinary .. => 0
  | .diagnostic => 9296

def Run.row (m : Nat) : Run → Row
  | .ordinary p b => board p m b
  | .diagnostic => Borrow.source m

def Run.cut (s : Run) (m : Nat) : Int := -↑(s.margin+4*date s.profile m)
def Run.span (s : Run) (m : Nat) := s.margin+3*date s.profile m+295

def rest (r : Nat) := (body (phase (r/246))).testBit (r%246)

theorem repeated (r : Nat) : rest (r%4182)=rest r := by
  rw [rest,rest,body,body,
    show phase (r%4182/246)%34=phase (r/246)%34 by unfold phase;omega,
    show r%4182%246=r%246 by omega]

theorem begin (s : Run) (m : Nat) : Past (s.row m) (s.cut m) := by
  intro i l
  cases s with
  | ordinary p b =>
    exact west p m b i (by simp only [Run.cut,Run.margin,Run.profile] at l;omega)
  | diagnostic =>
    have a := (Borrow.aligned m).1
    exact Borrow.source_west m i (by simp only [Run.cut,Run.margin,Run.profile] at l;omega)

theorem beyond (s : Run) (m : Nat) (i : Int) (l : s.cut m+↑(s.span m)≤i) :
    s.row m i=rest ((i-s.cut m).toNat-s.span m) := by
  have a : s.cut m+↑(s.span m)=port s.profile m+272 := by
    unfold Run.cut Run.span port
    omega
  have u : s.row m i=field (port s.profile m) i := by
    rw [a] at l
    cases s with
    | ordinary p b =>
      change port p m+272≤i at l
      rw [Run.row,board,if_neg (by omega),if_neg (by omega)]
      rfl
    | diagnostic =>
      change port .borrow m+272≤i at l
      rw [Run.row,Borrow.source,Borrow.load,if_neg (by unfold Borrow.point;omega),
        Borrow.input,board,if_neg (by omega),if_neg (by omega)]
      rfl
  rw [u,field,if_neg (by omega),block,rest,
    show (i-(port s.profile m+272)).toNat=(i-s.cut m).toNat-s.span m by omega]

def select : List Bool → Run
  | true::true::_ => .diagnostic
  | true::false::b::_ => .ordinary .enable b
  | false::_::b::_ => .ordinary .borrow b
  | _ => .ordinary .borrow false

def laps (w : List Bool) := w.length-3

def left : Period := ⟨List.ofFn fun i : Fin 2 => decide (i.val=1), by rw [List.length_ofFn];decide⟩
def right : Period := ⟨List.ofFn fun i : Fin 4182 => rest i.val, by rw [List.length_ofFn];decide⟩

theorem index (n r : Nat) (p : 0<n) (f : Nat → Bool) :
    Period.read ⟨List.ofFn fun i : Fin n => f i.val, by rw [List.length_ofFn];exact p⟩ r=f (r%n) := by
  simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]

theorem left_bit (r : Nat) : left.read r=decide (r%2=1) :=
  index 2 r (by decide) (fun i=>decide (i=1))

theorem right_bit (r : Nat) : right.read r=rest r :=
  (index 4182 r (by decide) rest).trans (repeated r)

def encoding : Encoding where
  left := left
  right := right
  start w := (select w).cut (laps w)
  data w := List.ofFn fun i : Fin ((select w).span (laps w)) =>
    (select w).row (laps w) ((select w).cut (laps w)+↑i.val)

theorem exact (w : List Bool) : encoding.row w=(select w).row (laps w) := by
  funext i
  rw [Encoding.row]
  simp only [encoding,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,left_bit,right_bit]
  split
  · rename_i h
    rw [begin _ _ _ h]
    have a : (select w).cut (laps w)%2=0 := by
      unfold Run.cut
      cases select w <;> simp only [Run.margin] <;> omega
    simp only [show ((select w).cut (laps w)-i-1).toNat%2=1 ↔ i%2=0 by omega]
  split
  · rw [show (select w).cut (laps w)+↑(i-(select w).cut (laps w)).toNat=i by omega]
  rw [beyond _ _ _ (by omega)]

theorem ordinary (p : Profile) (b : Bool) (v : List Bool) :
    let w := decide (p=.enable)::false::b::v
    encoding.row w=board p v.length b ∧ (detector.eventually (encoding.row w) ↔ b=true) := by
  dsimp only
  rw [exact]
  have e : select (decide (p=.enable)::false::b::v)=.ordinary p b := by cases p <;> rfl
  rw [e,laps,List.length_cons,List.length_cons,List.length_cons,
    show v.length+1+1+1-3=v.length by omega,Run.row]
  exact ⟨rfl,alarm _ _ _⟩

theorem diagnostic (v : List Bool) :
    encoding.row (true::true::true::v)=Borrow.source v.length := by
  rw [exact,laps,List.length_cons,List.length_cons,List.length_cons,
    show v.length+1+1+1-3=v.length by omega]
  rfl

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate.Station.Common
