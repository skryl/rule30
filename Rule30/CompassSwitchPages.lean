import Rule30.CompassSwitchMarker

/-!
A page has its program at rays 8 through 28. Page z is placed
at site 64z in the physical world. The inverse sweep is used
only to encode initial data before the two zero visits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Switch
open Ruler
open Four.Signed (East West earlier)
open Quick.Decade (field backward)

theorem seed.east (u : Bool) : East (seed u) := by
  intro j hj
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=8+↑i := ⟨(j-8).toNat,by omega⟩
  rw [armed]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show program<2^21 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem reverse {x y : Row} (hx : East x) (hy : East y) (t : Nat) {r : Int}
    (h : ∀ j≥r, frame x t j=frame y t j) : ∀ j≥r, x j=y j := by
  by_cases eq : x=y
  · exact fun j _ => congrFun eq j
  obtain ⟨k,d⟩ := exists_rightmost (r:=53) eq fun j hj =>
    (hx j (by omega)).trans (hy j (by omega)).symm
  have a : k<r := Int.lt_of_not_ge fun hk => (front d t).1 (h k hk)
  exact fun j hj => d.2 _ (by omega)

theorem seed.west (u : Bool) : West (seed u) (-2263) := by
  let x := frame (seed u) 146
  have e : East x := (east u).after _
  have g : West x (-146) := by
    intro i
    rw [show x=frame (seed u) 146 from rfl,frame,enters,Quick.Decade.row,
      show (-146:Int)-i+↑(146:Nat)= -↑i by omega,Quick.Decade.west]
  have q : earlier x 146=seed u := by
    funext j
    apply reverse (earlier.east e _) (east _) 146 (r:=j) _ _ (Int.le_refl _)
    have h := earlier.after e 146 0
    rw [Nat.add_zero,earlier] at h
    rw [h]
    exact fun _ _ => rfl
  have a := g.earlier e 73
  rw [show 2*73=146 by decide,q] at a
  exact a

theorem translate (x : Row) (d : Int) (t : Nat) (j : Int) :
    run (fun k => x (k+d)) t j=run x t (j+d) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    simp only [run,step,ih]
    rw [show j-1+d=j+d-1 by omega,show j+1+d=j+d+1 by omega]

theorem seed.far (u : Bool) (t i : Nat) (hi : t≤i) :
    run (seed u) t (-2263-i)=Quick.Decade.ground t i := by
  rw [← Four.Signed.stable,show (-2263:Int)-i= -1-i+(-2262) by omega,← translate]
  apply light_cone
  intro k _ hk
  obtain ⟨n,rfl⟩ : ∃ n : Nat, k= -1-↑n := ⟨(-1-k).toNat,by omega⟩
  rw [show (-1:Int)-n+(-2262)= -2263-n by omega,west,Four.Signed.base.west]

private theorem skew (t i : Nat) : field (t+64) (i+93)=field t i := by
  induction i generalizing t with
  | zero =>
    have a : ∀ u : Fin 10, field (u.val+64) (0+93)=field u.val 0 := by decide +kernel
    have b := a ⟨t%10,by omega⟩
    simp only [field,Nat.mod_mod,show (t%10+64)%10=(t+64)%10 by omega] at b
    exact b
  | succ i ih =>
    rw [Nat.succ_add,backward,backward t i,ih,Quick.Decade.ground,
      show t+64+1=t+1+64 by omega,ih]
    rfl

private theorem many (n i : Nat) :
    Quick.Decade.ground (64*n) (i+93*n)=Quick.Decade.ground 0 i := by
  unfold Quick.Decade.ground
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc,skew,ih]

def page (u : Bool) : Int → Row
  | .ofNat n => frame (seed u) (64*n)
  | .negSucc n => earlier (seed u) (64*(n+1))

def cut : Int → Int
  | .ofNat n => -2263-157*(n:Int)
  | .negSucc n => -2263-928*↑(n+1:Nat)

theorem page.pos (u : Bool) (n : Nat) : page u n=frame (seed u) (64*n) := rfl

theorem page.zero (u : Bool) : page u 0=seed u := by
  rw [show (0:Int)=↑(0:Nat) by rfl,page.pos,Nat.mul_zero,origin]

theorem page.neg (u : Bool) (n : Nat) : page u (-↑n)=earlier (seed u) (64*n) := by
  cases n with
  | zero => rw [Int.natCast_zero,Int.neg_zero,page.zero,Nat.mul_zero,earlier]
  | succ n => rfl

theorem page.east (u : Bool) (z : Int) : East (page u z) := by
  cases z with
  | ofNat n => exact (seed.east u).after _
  | negSucc n => exact earlier.east (seed.east u) _

theorem page.west (u : Bool) (z : Int) : West (page u z) (cut z) := by
  intro i
  cases z with
  | ofNat n =>
    rw [page,cut,frame,
      show (-2263:Int)-157*↑n-↑i+↑(64*n:Nat)= -2263-↑(i+93*n:Nat) by omega,
      seed.far _ _ _ (by omega),many]
  | negSucc n =>
    rw [page,cut,show 64*(n+1)=2*(32*(n+1)) by omega,
      show (-2263:Int)-928*↑(n+1:Nat)= -2263-29*↑(32*(n+1):Nat) by omega]
    exact (seed.west u).earlier (seed.east u) _ _

theorem page.succ (u : Bool) (z : Int) : frame (page u z) 64=page u (z+1) := by
  by_cases h : 0≤z
  · obtain ⟨n,rfl⟩ : ∃ n : Nat, z=n := ⟨z.toNat,by omega⟩
    rw [show (n:Int)+1=↑(n+1:Nat) by omega,page.pos,page.pos,Nat.mul_succ,add]
  obtain ⟨n,rfl⟩ : ∃ n : Nat, z= -↑(n+1:Nat) := ⟨(-z-1).toNat,by omega⟩
  rw [show -(↑(n+1:Nat):Int)+1= -↑n by omega,page.neg,page.neg,
    show 64*(n+1)=64+64*n by omega,earlier.after (seed.east u)]

theorem page.after (u : Bool) (z : Int) (n : Nat) :
    frame (page u z) (64*n)=page u (z+n) := by
  induction n with
  | zero => rw [Nat.mul_zero,origin,Int.natCast_zero,Int.add_zero]
  | succ n ih =>
    rw [Nat.mul_succ,add,ih,page.succ,show z+↑n+1=z+↑(n+1:Nat) by omega]

theorem page.armed (u : Bool) (z : Int) : Armed (page u z) := by
  let n := (-z).toNat
  have a : ∀ j≥8, page u z j=seed u j := by
    apply reverse (east _ _) (seed.east _) (64*n)
    obtain ⟨m,h⟩ : ∃ m : Nat, z+n=m := ⟨(z+n).toNat,by unfold n;omega⟩
    rw [after,h,pos]
    intro j hj
    obtain ⟨i,rfl⟩ : ∃ i : Nat, j=8+↑i := ⟨(j-8).toNat,by omega⟩
    exact (repeated (seed.armed u) m i).trans (repeated (seed.armed u) n i).symm
  intro i
  rw [a _ (by omega),seed.armed]

theorem page.clear (u : Bool) (z : Int) (j : Int) (hj : 29≤j) :
    page u z j=false := by
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=8+↑i := ⟨(j-8).toNat,by omega⟩
  rw [armed]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show program<2^21 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem page.next (u : Bool) (z : Int) :
    raw (page u (z+1))=(raw (page u z)).advance := by
  rw [← page.succ,(pass (page.armed u z)).2]

def world (u : Bool) (z : Int) : Row := fun j => page u z (j-64*z)

theorem world.zero (u : Bool) : world u 0=seed u := by
  funext j
  rw [world,page.zero,show j-64*0=j by omega]

theorem world.west (u : Bool) (z : Int) : West (world u z) (cut z+64*z) := by
  intro i
  rw [world,show cut z+64*z-i-64*z=cut z-i by omega,page.west]

theorem world.east (u : Bool) (z : Int) (j : Int) (hj : 29+64*z≤j) :
    world u z j=false := page.clear _ _ _ (by omega)

theorem world.at (u : Bool) (z : Int) (t : Nat) (j : Int) :
    run (world u z) t j=frame (page u z) t (j-64*z-t) := by
  rw [frame,Int.sub_add_cancel,show j-64*z=j+(-(64*z)) by omega]
  exact translate (page u z) (-(64*z)) t j

theorem world.after (u : Bool) (z : Int) (n : Nat) :
    run (world u z) (64*n)=world u (z+n) := by
  funext j
  rw [world.at,page.after,world,show j-64*z-↑(64*n:Nat)=j-64*(z+n) by omega]

theorem world.pos (u : Bool) (n : Nat) : world u n=run (seed u) (64*n) := by
  rw [← world.zero u,world.after,Int.zero_add]

end Rule30.Rotor.Front.Pair.Compass.Switch
