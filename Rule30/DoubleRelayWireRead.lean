import Rule30.DoubleRelayWireSim

/-!
The frame is self-locating from a right support bound. Read digit
programs by their physical openings. The leading toggles, X records
and two terminal toggles distinguish every active source state.
-/
namespace Rule30.Two.Feedback.Five.Watch.Wire

def digit (x : Row) : OutPort.Digit := ⟨OutPort.opened x%4,by omega⟩
def inspect (x : Row) : Nat → Tape
  | 0 => []
  | n+1 => digit x::inspect (OutPort.step x) n

def position (m : Nat) (x : Row) (b : Nat) :=
  Odometer.first (fun i => x (right m 0+b-i)) (13*m+b)
def read (m : Nat) (x : Row) (b : Nat) :=
  let k := (position m x b-b)/13
  let u := localRow m k x
  if k=0 then rest else parse (inspect u k) (u 0)

def Bounded (m : Nat) (x : Row) (b : Nat) := ∀ i>right m 0+b,x i=false

variable {m a n p b : Nat} {ds : Tape} {q : Bool} {x : Row} {j : Int}

theorem At.inspect (h : At m x ds q) :
    Wire.inspect (view m ds x) ds.length=ds := by
  induction ds generalizing x q with
  | nil => rfl
  | cons d ds ih =>
    have e : digit (view m (d::ds) x)=d := by
      apply Fin.ext
      rw [digit]
      change OutPort.opened _%4=d.val
      rw [h.opened,Nat.mod_eq_of_lt d.isLt]
    rw [List.length_cons,Wire.inspect,e,←advance,ih h.next]

theorem East.locate (e : East x j) (l : right m m≤j) (u : Bounded m x b) :
    position m x b=(right m 0+b-j).toNat := by
  have h : j≤right m 0+b := by
    by_cases g : j≤right m 0+b
    · exact g
    have f := u j (by omega);rw [e.top] at f;contradiction
  obtain ⟨f,v,w⟩ := Odometer.first_spec (fun i => x (right m 0+b-i)) (13*m+b)
  change x (right m 0+b-position m x b)=false → position m x b=13*m+b at w
  by_cases g : j<right m 0+b-position m x b
  · have d := w (e.far _ g)
    unfold right at *;omega
  by_cases z : right m 0+b-position m x b<j
  · have p : x (right m 0+b-↑(right m 0+b-j).toNat)=false :=
      v (right m 0+b-j).toNat (by unfold position at z;omega)
    rw [show right m 0+↑b-↑(right m 0+b-j).toNat=j by omega,e.top] at p
    contradiction
  omega

theorem At.bounded (h : At m x ds q) : Bounded m x 0 :=
  fun i hi => h.east.far _ (by unfold right at *;omega)

theorem At.read (h : At m x ds q) (pos : 0<ds.length) (b : Nat) : Wire.read m x b=parse ds q := by
  have e : position m x b=13*ds.length+b := by
    rw [h.east.locate (by unfold right;omega)
      (fun i hi => h.bounded i (by omega : right m 0+↑(0:Nat)<i))]
    have l := h.le
    unfold right
    omega
  have g := h.gate
  have k := h.inspect
  unfold view at g k
  simp only [Wire.read,e,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0<13),
    if_neg (Nat.ne_of_gt pos),k,g]

theorem Live.read {s : Config Label} (h : Live m s x) (u : Bounded m x b) :
    Wire.read m x b=s := by
  cases h with
  | scan e => rw [e.read (by rw [bankLength];omega),readBank]
  | change e => rw [e.read (by rw [tailLength];omega),readTail]
  | @silent x j e l _ =>
    have g := e.locate (by unfold right at *;omega) u
    unfold Wire.read
    rw [g]
    simp only [show ((right m 0+↑b-j).toNat-b)/13=0 by omega,if_true]

theorem Live.unique {s z : Config Label} (h : Live m s x) (g : Live m z x) : s=z := by
  have e : ∃ i, Bounded m x i := by
    cases h with
    | scan e | change e => exact ⟨0,e.bounded⟩
    | @silent x j e l _ => exact ⟨(j-right m 0).toNat,fun i hi => e.far i (by omega)⟩
  obtain ⟨i,u⟩ := e
  exact (h.read u).symm.trans (g.read u)

end Rule30.Two.Feedback.Five.Watch.Wire
