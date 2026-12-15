import Rule30.DoubleLiveLiftRead

/-!
A route needs one active address. The increment delays and the
zero flag depend only on current or subsequent physical bits.
Every qualifying choice of a new transfer ray works.
-/
namespace Rule30.Two.Lift
open Ladder (P beat combine PC program state)

inductive Ready (r : Nat → Int) (x : Row) : Nat → Prop
  | idle {j n : Nat} (h : Idle r x j n) : Ready r x j
  | run {i n o k} (h : Window r x i n o k) : Ready r x (level n i)

def Restart (r : Nat → Int) (x : Row) (j n l t : Nat) :=
  ∃ i u, Gate r (beat x (inc r x n false)) j (n+1) i u ∧
    l=level (n+1) i ∧ t=inc r x n false+stride (n+1)*u

def Route (r : Nat → Int) (x : Row) (j l t : Nat) :=
  let n := mass r j x
  if mode r j x then
    if n%2=1 then l=j ∧ t=inc r x n true
    else Restart r x j n l t
  else
    l=j ∧ t=(if flag x n (r j) then
      if x (r j) then stride n*(P (j-(n+2))-2*n) else unlock n
    else stride n*1)

variable {r : Nat → Int} {x : Row} {i j l n k t : Nat} {o : Bool}

theorem Idle.route (h : Idle r x j n) :
    Route r x j l t ↔ if n%2=1 then l=j ∧ t=inc r x n true
      else Restart r x j n l t := by
  rw [Route,(h.data.read h.room).1,(h.data.read h.room).2]
  rfl

theorem Window.route (h : Window r x i n o k) :
    Route r x (level n i) l t ↔ l=level n i ∧ t=(
      if k=0 then if o then stride n*(P i-2*n) else unlock n
      else stride n*1) := by
  have e := h.data.read (i:=level n i) (by unfold level;omega)
  simp only [Route,e.1,e.2,Bool.false_eq_true,if_false,h.raw.zero.1,h.raw.raw,
    decide_eq_true_eq,show level n i-(n+2)=i by unfold level;omega]

theorem Ready.exists_route (h : Ready r x j) : ∃ l t, Route r x j l t := by
  cases h with
  | @idle j n h =>
    by_cases a : n%2=1
    · exact ⟨j,_,by rw [h.route,if_pos a];exact ⟨rfl,rfl⟩⟩
    obtain ⟨i,u,g⟩ := gate h.grow.field j (n+1)
    exact ⟨_,_,by rw [h.route,if_neg a];exact ⟨i,u,g,rfl,rfl⟩⟩
  | run h => exact ⟨_,_,by rw [h.route];exact ⟨rfl,rfl⟩⟩

theorem Ready.running (h : Ready r x j) : ¬stopped program (read r j x) := by
  cases h with
  | @idle j n h =>
    rw [h.readback]
    cases e : Ladder.odd n <;> simp [Lift.idle,e,stopped,program]
  | run h =>
    rw [h.readback];exact Ladder.running _ _ _

theorem boost_step (e : n%2=1) : step program (idle n)=idle (n+1) := by
  have p : (n+1)%2≠1 := by omega
  simp [idle,Ladder.odd,e,p,step,program]

theorem grow_step (e : n%2≠1) :
    step program (idle n)=state (n+1) true (2*(n+1)) := by
  rw [Ladder.start_X]
  simp [idle,Ladder.odd,e,step,program]

theorem rise_step (e : n%2=1) : step program (state n false 0)=idle n := by
  rw [Ladder.empty_Y e]
  simp [idle,Ladder.odd,e,step,program]

theorem Ready.law (h : Ready r x j) (u : Route r x j l t) :
    0<t ∧ Ready r (beat x t) l ∧ read r l (beat x t)=step program (read r j x) := by
  cases h with
  | @idle j n h =>
    rw [h.readback]
    rw [h.route] at u
    split at u
    next e =>
      obtain ⟨rfl,rfl⟩ := u
      exact ⟨inc_pos ..,.idle (h.boost e),by rw [(h.boost e).readback,boost_step e]⟩
    next e =>
      obtain ⟨i,v,g,rfl,rfl⟩ := u
      have a := h.launch e g
      rw [combine,grow_step e]
      exact ⟨Nat.lt_of_lt_of_le (inc_pos ..) (Nat.le_add_right _ _),.run a,a.readback⟩
  | @run i n o k h =>
    rw [h.readback]
    rw [h.route] at u
    obtain ⟨rfl,rfl⟩ := u
    cases k with
    | succ k =>
      have b := h.valid
      rw [if_neg (by omega),Ladder.regular (by omega)]
      exact ⟨Nat.mul_pos (stride_pos _) (by decide),.run h.move,h.move.readback⟩
    | zero =>
      rw [if_pos rfl]
      cases o with
      | true =>
        rw [if_pos rfl,Ladder.turn]
        exact ⟨Nat.mul_pos (stride_pos _) h.reverse.1,.run h.reverse.2.1,
          h.reverse.2.1.readback⟩
      | false =>
        rw [if_neg (by decide),rise_step h.odd]
        exact ⟨Nat.lt_of_lt_of_le (stride_pos _) (Nat.le_add_right _ _),
          .idle h.rise.2,h.rise.2.readback⟩

end Rule30.Two.Lift
