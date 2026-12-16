import Rule30.DoubleRelayBobbinTrackSoloFenceKnockPast

/-! One moving ray determines both boundary traces. At a clock tap, half of a cycle reverses the tap while preserving the neighbor. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
set_option Elab.async false
set_option maxHeartbeats 2000000

structure Cycle (x : Row) (d : Int) (q : Nat) : Prop where
  pos : 0<q
  even : q%2=0
  hit : Rightmost (Ruler.frame x q) x d

variable {x : Row} {q : Nat} {d : Int}

def contact (x : Row) (d : Int) (t : Nat) := Ruler.frame x t d || Ruler.frame x t (d+1)

theorem Cycle.phase (h : Cycle x d q) (t : Nat) :
    Ruler.frame x (t+q) d=(!Ruler.frame x t d) ∧
      Ruler.frame x (t+q) (d+1)=Ruler.frame x t (d+1) := by
  rw [Nat.add_comm,Ruler.add]
  exact ⟨Bool.eq_not_of_ne (Ruler.front h.hit t).1,(Ruler.front h.hit t).2 _ (by omega)⟩

theorem Cycle.repeatAt (h : Cycle x d q) (t : Nat) :
    contact x d (t+2*q)=contact x d t := by
  rw [contact,contact,show t+2*q=t+q+q by omega,(h.phase _).1,(h.phase _).2,
    (h.phase _).1,(h.phase _).2,Bool.not_not]

theorem Cycle.reduced (h : Cycle x d q) (t : Nat) :
    contact x d (t%(2*q))=contact x d t := by
  have recur (k : Nat) : contact x d (t%(2*q)+2*q*k)=contact x d (t%(2*q)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,h.repeatAt,ih]
  simpa only [Nat.mod_add_div] using (recur (t/(2*q))).symm

theorem propagate (x : Row) (t : Nat) (i : Int) :
    Ruler.frame x (t+1) i=(Ruler.frame x t i ^^ contact x (i+1) t) := by
  rw [Ruler.add,contact]
  simp only [Ruler.frame,run,Rule30.step,Int.natCast_one,Int.add_sub_cancel,localRule]

theorem shadow (x : Row) (d : Int) (t : Nat) :
    (Ruler.frame x t (d-1) ^^ Ruler.frame x (t+1) (d-1))=contact x d t := by
  rw [propagate,Int.sub_add_cancel]
  exact (show ∀a b : Bool, (a ^^ (a ^^ b)) = b by decide) _ _

def Film (q : Nat) := Fin (2*q+1) → Bool
def sample (x : Row) (d : Int) (q : Nat) : Film q := fun n=>Ruler.frame x n.val (d-1)
def change (f : Film q) (t : Nat) : Bool :=
  if l : t%(2*q)<2*q then
    f ⟨t%(2*q),by omega⟩ ^^ f ⟨t%(2*q)+1,by omega⟩
  else false

theorem Cycle.read (h : Cycle x d q) (t : Nat) :
    change (sample x d q) t=contact x d t := by
  have z := h.pos
  rw [change,dif_pos (Nat.mod_lt _ (show 0<2*q by omega))]
  exact (shadow x d _).trans (h.reduced t)

def neighbor (f : Film q) (t : Nat) := change f t && change f (t+q)

theorem Cycle.second (h : Cycle x d q) (t : Nat) :
    neighbor (sample x d q) t=Ruler.frame x t (d+1) := by
  rw [neighbor,h.read,h.read,contact,contact,(h.phase t).1,(h.phase t).2]
  exact (show ∀a b : Bool,((a||b) && ((!a)||b))=b by decide) _ _

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
