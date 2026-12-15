import Rule30.TwoSixValveDualPulseWindow

/-!
Extract the final physical request from an arbitrary transition.
Its discovered line is also the next command's observation line.
-/
namespace Rule30.Two.Six.Valve.Dual.Pulse
open Ray.Field (Board Calibrated)
open Ray (Table)
open Track (Line Port Found First Listen Pass Machine)

variable {m : Nat} {s : Board} {u v b : Port} {z : Line} {p : Table m}
variable {lag d x j k o : Nat} {w : List Nat} {mode : Mode}

structure Last (s : Board) (v b : Port) (z : Line) (lag d : Nat) : Prop where
  found : Found s (b.width+6) z
  first : First (Track.check s z b 6 (Log.target d)) (Track.launch b z lag) v.now
  claimed : v=Track.claim s z b 3 v.now

theorem Last.width (g : Last s v b z lag d) : v.width=b.width+3 := by
  rw [g.claimed];rfl

theorem Last.listen (g : Last s v b z lag d) : Listen s v z := by
  have l := g.first.1
  unfold Track.launch at l
  exact ⟨by rw [g.width];exact g.found,by omega⟩

theorem requested (e : Track.Write s u lag d v) :
    ∃ z, Last s v u z lag d := by
  obtain ⟨z,f,_,y,rfl⟩ := e
  exact ⟨z,f,y,rfl⟩

theorem write_time (e : Track.Write s u lag d v) : u.now<v.now := by
  obtain ⟨_,g⟩ := requested e
  have := g.first.1
  unfold Track.launch at this
  omega

theorem pass_time (e : Pass s u w v) : u.now≤v.now := by
  induction e with
  | nil => exact Nat.le_refl _
  | cons y _ ih => exact Nat.le_trans (Nat.le_of_lt (write_time y)) ih

theorem preserved (e : Pass s u w v) (t : Track.Valid s u) : Track.Valid s v := by
  induction e with
  | nil => exact t
  | cons y _ ih => exact ih (Track.Move.result t y (by decide)).1

theorem flow_last (e : Flow s o mode u x j k v) (t : Track.Valid s u) :
    ∃ b z lag d, u.now≤b.now ∧ Track.Valid s b ∧ Last s v b z lag d := by
  induction e with
  | last g =>
    obtain ⟨z,f⟩ := requested g
    exact ⟨_,z,_,_,Nat.le_refl _,t,f⟩
  | more _ g _ ih =>
    obtain ⟨_,_,_,_,q,y,f⟩ := ih (Track.Move.result t g (by decide)).1
    exact ⟨_,_,_,_,Nat.le_trans (Nat.le_of_lt (write_time g)) q,y,f⟩

variable {a : Log.Entry m} {r q : Machine m} {n : Nat} {c : Ray.State m}

theorem final_request (e : Dispatch s p r q) (l : Track.Valid s r.port) :
    ∃ b z lag d, r.port.now≤b.now ∧ Track.Valid s b ∧ Last s q.port b z lag d := by
  obtain ⟨_,_,_,_,t,g,rfl⟩ := e
  obtain ⟨_,_,_,_,k,y,f⟩ := flow_last g (preserved t l)
  exact ⟨_,_,_,_,Nat.le_trans (pass_time t) k,y,f⟩

theorem later (e : Dispatch s p r q) (t : Track.Valid s r.port) : r.port.now<q.port.now := by
  obtain ⟨_,_,_,_,l,_,f⟩ := final_request e t
  have := f.first.1
  unfold Track.launch at this
  omega

theorem layout (g : Encodes s q a) : q.port.width=offset q+3*q.digits := by
  obtain ⟨w,y,t⟩ := g.record
  rw [y.index,offset,t,g.digits]
  simp only [Log.address,List.length_append,List.length_map]
  omega

theorem length (h : Calibrated s) (r : Head s) (g : Reach s p c n q) :
    n<q.digits := by
  induction n generalizing q with
  | zero =>
    have y := represented h r g
    rw [y.digits]
    exact y.valid.1
  | succ n ih =>
    cases g with
    | more e t =>
      obtain ⟨_,_,_,_,_,_,rfl⟩ := t
      exact Nat.succ_lt_succ (ih e)

end Rule30.Two.Six.Valve.Dual.Pulse
