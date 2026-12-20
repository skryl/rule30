import Rule30.LampStopBorrowToggleContactOctetFieldCarry

/-!
A local test on the actual controller orbit, at every depth.
Two phases a half-cycle apart select HOLD and FLIP at the target.
A single generated cell changes the held result to its complement.
At gaps one or two this cell is exactly the preceding digit. At
larger gaps it is an intermediate ray.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 7700

def gate (x : Row) (q : Int) := x (q+1) || x (q+2)

def Direct (x : Row) (q p : Int) :=
  let z := change x p true
  x p=false ∧ z p=true ∧ (∀r,r≠p → z r=x r) ∧
    frame x 1 q=x q ∧ frame z 1 q= !x q

def Contact (x y : Row) (q p : Int) :=
  ∃r,q<r ∧ r≤q+2 ∧ r≤p ∧ (p≤q+2 → r=p) ∧
    y r=true ∧ frame y 1 q= !y q ∧ Direct x q r

private theorem tick (x : Row) (q : Int) : frame x 1 q=(x q ^^ gate x q) := by
  rw [HiddenTile.advance,Ruler.origin,localRule]
  rfl

private theorem test {x : Row} {q r : Int} (g : gate x q=false)
    (l : q<r) (u : r≤q+2) : Direct x q r := by
  have e : x r=false := by
    unfold gate at g
    simp only [Bool.or_eq_false_iff] at g
    rcases show r=q+1 ∨ r=q+2 by omega with a|a
    · rw [a];exact g.1
    rw [a];exact g.2
  let z := change x r true
  have b : z r=true := by simp [z,change,HiddenTile.Relay.put,e]
  have w (i) (a : i≠r) : z i=x i := by simp [z,change,HiddenTile.Relay.put,a]
  have m : gate z q=true := by
    rw [gate]
    rcases show q+1=r ∨ q+2=r by omega with a|a
    · rw [a,b,Bool.true_or]
    rw [a,b,Bool.or_true]
  exact ⟨e,b,w,by rw [tick,g,Bool.xor_false],
    by change frame z 1 q=_;rw [tick,m,w _ (by omega),Bool.xor_true]⟩

private theorem wired {x y : Row} {p q : Int} (l : q<p) (h : Rightmost y x p)
    (a : gate x q=false) (b : gate y q=true) : Contact x y q p := by
  have c : frame y 1 q= !y q := by rw [tick,b,Bool.xor_true]
  by_cases u : p≤q+2
  · have t := test a l u
    have e : y p=true := by
      have z := h.1
      rw [t.1] at z
      cases g : y p <;> simp [g] at *
    exact ⟨p,l,u,by omega,fun _=>rfl,e,c,t⟩
  unfold gate at b
  rcases Bool.or_eq_true_iff.mp b with g|g
  · exact ⟨q+1,by omega,by omega,by omega,by omega,g,c,test a (by omega) (by omega)⟩
  exact ⟨q+2,by omega,by omega,by omega,by omega,g,c,test a (by omega) (by omega)⟩

theorem touch (d : Bool) (i t : Nat) :
    ∃m,t≤m ∧ m<t+span i ∧
      let x := frame (start d) m
      let y := frame (start d) (m+span i)
      let p := tap d i
      let q := tap d (i+1)
      Rightmost y x p ∧ (Contact x y q p ∨ Contact y x q p) := by
  let q := tap d (i+1)
  let f := fun k => frame (start d) (t+k) q
  have e : f (span i+span i)= !f 0 := by
    rw [←twice]
    exact (digit d (i+1)).flip t
  obtain ⟨k,l,u⟩ := mismatch f _ e
  let x := frame (start d) (t+k)
  let y := frame (start d) (t+k+span i)
  have h : Rightmost y x (tap d i) := (digit d i).shift _
  have w : gate x q≠gate y q := by
    intro z
    apply u
    unfold f
    rw [←Nat.add_assoc,←Nat.add_assoc t (k+span i) 1,←Nat.add_assoc t k (span i),
      Ruler.add (start d) (t+k) 1,Ruler.add (start d) (t+k+span i) 1]
    change (frame x 1 q ^^ x q)=(frame y 1 q ^^ y q)
    rw [tick,tick,z]
    exact (by decide : ∀a b c : Bool,(a ^^ c ^^ a)=(b ^^ c ^^ b)) _ _ _
  refine ⟨t+k,by omega,by omega,h,?_⟩
  rcases (by decide : ∀a b : Bool,a≠b → (a=false ∧ b=true) ∨ (b=false ∧ a=true))
    _ _ w with g|g
  · exact Or.inl (wired (grows d i) h g.1 g.2)
  exact Or.inr (wired (grows d i) ⟨Ne.symm h.1,fun r l=>(h.2 r l).symm⟩ g.1 g.2)

theorem five (d : Bool) (i : Fin 4) (t : Nat) :
    ∃m,t≤m ∧ m<t+span (i.val+1) ∧
      Direct (frame (start d) m) (tap d (i.val+1)) (tap d i.val) := by
  have l : tap d i.val≤tap d (i.val+1)+2 := by
    rw [low d ⟨i.val,by omega⟩,low d ⟨i.val+1,by omega⟩]
    exact (by decide +kernel : ∀k:Fin 4,
      (↑(ray ⟨k.val,by omega⟩):Int)≤↑(ray ⟨k.val+1,by omega⟩)+2) i
  obtain ⟨m,a,b,_,h⟩ := touch d i.val t
  rw [twice]
  rcases h with ⟨r,_,_,_,e,_,_,g⟩|⟨r,_,_,_,e,_,_,g⟩
  · rw [e l] at g
    exact ⟨m,a,by omega,g⟩
  rw [e l] at g
  exact ⟨m+span i.val,by omega,by omega,g⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field
