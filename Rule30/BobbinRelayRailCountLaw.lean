import Rule30.BobbinRelayRailCountHalf

/-! At large counts, successful transfer across ANY fixed number of
raw rays and scan depths has a prescribed numerical effect. This
also rules out using unannounced rotations by half a pulse. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Force
open RingScan Carry Shadow.Control
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {x y : Tape} {a w k i j r : Nat}

theorem east (h : ∀ t<a,x t=y t) (d : Nat) (u : Nat) (l : u<a) :
    passes x d u=passes y d u := by
  have b : Same x y u u d := fun s _ => cutoff (fun z v => h z (by omega)) s
  exact (b.keep (Nat.le_refl _)).mpr (h u l)

theorem carries (h : ∀ t<a,x t=y t) (hx : Holds x a i) : Holds y a i := by
  rw [Holds,launch (x:=y) (y:=x) (fun _ l => (h _ l).symm),
    ←launch (x:=x) (fun _ _ => rfl : ∀j<a,x j=x j)]
  exact hx

theorem placed (h : ∀ t<a,x t=y t) (hx : Band x (a+w) 0 (cost w))
    (hy : Holds y (a+w) j) (s : 0<a) (r : cost w≤7*(j+1)) : Holds x (a+w) j := by
  have t := records (x:=x) (y:=y) (fun _ _ => cutoff h _) hx (band hy r) s s (by omega)
  apply carries (x:=y) _ hy
  intro u b
  by_cases q : u<a
  · exact (h _ q).symm
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt q)
  exact (t u (by omega)).symm

theorem halfStock (h : Ready x a i stock) : Window x a 14 half := by
  have l : ∀ i : Fin 14, stock i.val=half i.val := by decide +kernel
  exact fun t b => (congrFun h.tail t).trans (l ⟨t,b⟩)

theorem blocked (h : ∀ t<a,x t=y t) (hx : Ready x (a+r) i stock)
    (hy : Holds y (a+(r+14)) j) (s : 0<a) (u : cost (r+14)≤7*(i+1))
    (v : cost (r+14)≤7*(j+1)) : False := by
  have w := halfStock hx
  have b := (track w hx.profile).1
  have q : Band x (a+(r+14)) 0 (cost (r+14)) :=
    fun z p => by rw [←Nat.add_assoc]; exact b z (by omega)
  have g := placed h q hy s v
  rw [←Nat.add_assoc] at g
  exact impossible w hx.profile g

theorem tied (h : ∀ t<a,x t=y t) (hx : Holds x (a+w) i)
    (hy : Holds y (a+w) j) (s : 0<a) (u : cost w≤7*(i+1)) (v : cost w≤7*(j+1)) :
    i=j := by
  have t := placed h (band hx u) hy s v
  exact Nat.le_antisymm (ordered (x:=x) (y:=x) (k:=0) (fun _ _ => rfl) t hx) (ordered (x:=x) (y:=x) (k:=0) (fun _ _ => rfl) hx t)

/-- A convenient sufficient height, chosen uniformly for all word contents. -/
def highEnough (i j w k : Nat) := k+5*(w/2)+80≤7*(i+1) ∧ 5*(w/2)+80≤7*(j+1)

theorem law (hx : Holds x a i) (hy : Holds (passes x k) (a+w) j)
    (s : highEnough i j w k) : 28*j+4*k=28*i+w := by
  unfold highEnough at s
  have u := aligned hx hy (by omega) (by omega)
  have t := large hx
  let z := Rec.concat x a stock
  let y := Rec.concat (passes x k) (a+w) wave28
  have h (p : Nat) (l : p<a) : passes z k p=y p :=
    (east (x:=z) (y:=x) (fun i b => if_pos b) k p l).trans (if_pos (by omega)).symm
  have g : Holds y (a+(w+28)) (j+1) := by
    rw [←Nat.add_assoc]
    exact Counter.shift (fun i l => (congrFun (extend hy wave28).tail i).trans rfl)
      (extend hy wave28).profile
  let m := (w+28-4*(k%7))/28
  have f := along (ordinary (extend hx stock) k (by omega)) m
  rw [Nat.add_assoc a] at f
  rcases show w+28=4*(k%7)+28*m ∨ w+28=4*(k%7)+28*m+14 by unfold m;omega with b|b
  · rw [←b] at f
    have e := tied h f.profile g (by omega) (by unfold cost m;omega) (by unfold cost;omega)
    unfold m at e;omega
  rw [b] at g
  exact False.elim (blocked h f g (by omega) (by unfold cost m;omega) (by unfold cost m;omega))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Force
