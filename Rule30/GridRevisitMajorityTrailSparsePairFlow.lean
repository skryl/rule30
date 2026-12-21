import Rule30.GridRevisitMajorityTrailSparsePair

/-!
Every prefix of an independently loaded two-cell stream runs on the same orbit. The current operand crosses all earlier commands in reverse order.
-/
namespace Rule30.Grid.Revisit.Majority.Trail.Sparse
open Ruler (frame)
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
set_option Elab.async false
variable {x y : Row} {j i : Int} {n d k p t : Nat}

abbrev Program := Nat → Digit
variable {w : Nat} {f g : Program}

def cell (w k : Nat) := pin (paired w) k
def tick (w k : Nat) := date (paired w) k

theorem apart (w : Nat) (e : k<n) : cell w k+1<cell w n := by
  have j:=strict (paired w) e
  unfold cell pin;omega

def past (f : Program) : Nat → Digit → Digit
  | 0, v => v
  | k+1, v => past f k (combine (f k) v)

def value (f : Program) (k : Nat) := past f k (f k)

def fold (f : Program) (k : Nat) : Program :=
  fun i=>if i=k then combine (f k) (f (k+1)) else f i

theorem earlier (e : ∀i<k,f i=g i) (a : Digit) : past f k a=past g k a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [past,past,e _ (by omega),ih (fun i l=>e i (by omega))]

theorem advance (f : Program) (k : Nat) : value (fold f k) k=value f (k+1) := by
  rw [value,value,past,earlier (k:=k) (f:=fold f k) (g:=f) (fun i e=>if_neg (by omega)),fold,if_pos rfl]

structure Packet (w : Nat) (x : Row) (f : Program) (k : Nat) : Prop where
  raw : ∀i≤k,sample x (cell w i)=f i
  quiet : ∀i<k,∀j,cell w i+1<j → j<cell w (i+1) → x j=false

theorem Pack (h : Packet w x f (k+1)) :
    let t:=(paired w).gap (tick w k)
    Packet w (frame x t) (fold f k) k ∧
      ∀i : Int,-↑w≤i → i<0 → frame x t i=x i := by
  let d:=tick w k
  let t:=(paired w).gap d
  have low:=nonnegative (paired w) k
  have c : cell w k=2*d := rfl
  have b : cell w (k+1)=2*d+2*t := by simp [cell,pin,date,d,t,tick];omega
  have r:=h.quiet k (by omega)
  rw [c,b] at r
  obtain ⟨q,e⟩:=collide (w:=w) (d:=d) r
  rw [←b,←c,h.raw _ (by omega),h.raw _ (by omega)] at e
  refine ⟨⟨?_,?_⟩,fun i g a=>q _ g (by omega)⟩
  · intro i a
    by_cases z : i=k
    · subst i
      rw [fold,if_pos rfl]
      exact e
    have f:=apart w (by omega : i<k)
    have p : 0≤cell w i:=nonnegative (paired w) i
    rw [fold,if_neg z,←h.raw i (by omega),sample,sample,
      q (cell w i) (by omega) (by omega),q (cell w i+1) (by omega) (by omega)]
  intro i l j a g
  have p : 0≤cell w i:=nonnegative (paired w) i
  have y : cell w (i+1)≤cell w k := by
    by_cases z : i+1=k
    · rw [z];exact Int.le_refl _
    have f:=apart w (by omega : i+1<k);omega
  rw [q _ (by omega) (by omega),h.quiet i (by omega) _ a g]

theorem Packet.exec (h : Packet w x f k) :
    sample (frame x (tick w k)) 0=value f k ∧
      ∀i : Int,-↑w≤i → i<0 → frame x (tick w k) i=x i := by
  induction k generalizing f x with
  | zero =>
    rw [tick,date,Ruler.origin]
    exact ⟨h.raw _ (Nat.le_refl _),fun _ _ _=>rfl⟩
  | succ k ih =>
    obtain ⟨p,v⟩ := Pack h
    obtain ⟨a,b⟩ := ih p
    rw [tick,date,Nat.add_comm,Ruler.add,←advance]
    exact ⟨a,fun i l r=>(b _ l r).trans (v _ l r)⟩

end Rule30.Grid.Revisit.Majority.Trail.Sparse
