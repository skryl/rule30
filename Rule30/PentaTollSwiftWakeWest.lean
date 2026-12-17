import Rule30.PentaTollSwiftWakeGate

/-!
Local availability of a westbound transfer. On any moving digit
except the lowest one, both values actually occur when the site
one step to the west is empty. The only clock used in the argument
is a half-period of the digit. The orbit needs no clock input.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.West
set_option Elab.async false
set_option maxHeartbeats 1200000

/-- Five consecutive cells, with the source digit in the center. -/
structure Lane where
  w : Bool
  z : Bool
  y : Bool
  g : Bool
  h : Bool

/-- Local moving-frame equations and the rightmost change at even delay d. -/
structure Walk (f : Nat → Lane) (d : Nat) : Prop where
  even : ∃ k,d=k+k
  flip : ∀ t,(f (t+d)).y=(!(f t).y)
  right : ∀ t,(f (t+d)).g=(f t).g
  far : ∀ t,(f (t+d)).h=(f t).h
  left : ∀ t,(f (t+1)).w=((f t).w ^^ ((f t).z || (f t).y))
  near : ∀ t,(f (t+1)).z=((f t).z ^^ ((f t).y || (f t).g))
  center : ∀ t,(f (t+1)).y=((f t).y ^^ ((f t).g || (f t).h))
  side : ∀ t,(f t).g=false → (f t).h=true → (f (t+1)).g=true

variable {d : Nat} {f : Nat → Lane}

theorem evenRun {a : Nat → Bool} {s : Nat}
    (h : ∀ t,s≤t → a (t+1)=(!a t)) (e : ∃ k,d=k+k) :
    a (s+d)=a s := by
  obtain ⟨k,rfl⟩ := e
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show s+(k+1+(k+1))=s+(k+k)+1+1 by omega,h _ (by omega),
        h _ (by omega),Bool.not_not,ih]

theorem Walk.low (p : Walk f d) : ∃ t,(f t).z=false ∧ (f t).y=false := by
  apply Classical.byContradiction
  intro no
  have z (t : Nat) (a : (f t).y=false) : (f t).z=true := by
    cases e : (f t).z
    · exact False.elim (no ⟨_,e,a⟩)
    rfl
  have force (t : Nat) (g : (f t).g=false) (h : (f t).h=true)
      (a : (f t).y=false) : False := by
    have first : (f (t+1)).y=true := by rw [p.center,a,g,h];rfl
    have second : (f (t+1)).z=true := by rw [p.near,z _ a,a,g];rfl
    apply no
    refine ⟨t+1+1,?_,?_⟩
    · rw [p.near,first,second];rfl
    rw [p.center,first,p.side t g h];rfl
  have drive (t : Nat) : ((f t).g || (f t).h)=(f t).g := by
    cases g : (f t).g
    · cases h : (f t).h
      · rfl
      exfalso
      cases a : (f t).y
      · exact force t g h a
      exact force (t+d) ((p.right t).trans g) ((p.far t).trans h) (by rw [p.flip,a];rfl)
    rfl
  let bit (t : Nat) := ((f t).z ^^ (f (t+d)).z ^^ (f t).y)
  have change (t : Nat) : bit (t+1)=(!bit t) := by
    unfold bit
    rw [show t+1+d=t+d+1 by omega,p.near,p.near,p.center,p.flip,p.right,drive]
    exact (show ∀ a b c g : Bool,
      ((a ^^ (c || g)) ^^ (b ^^ ((!c) || g)) ^^ (c ^^ g))=(!(a ^^ b ^^ c)) by decide)
        _ _ _ _
  have v : ∃ t,(f t).y=false := by
    cases a : (f 0).y
    · exact ⟨0,a⟩
    exact ⟨0+d,by rw [p.flip,a];rfl⟩
  obtain ⟨t,a⟩ := v
  have same := evenRun (a:=bit) (s:=t) (fun u _ => change u) p.even
  have b : (f (t+d+d)).y=false := by rw [p.flip,p.flip,a];rfl
  unfold bit at same
  rw [z _ b,z _ a,p.flip,a] at same
  cases e : (f (t+d)).z <;> rw [e] at same <;> contradiction

theorem Walk.high (p : Walk f d) : ∃ t,(f t).z=false ∧ (f t).y=true := by
  apply Classical.byContradiction
  intro no
  have stop (t : Nat) (a : (f t).y=true) : (f (t+1)).y=false := by
    have e : (f t).z=true := by
      cases v : (f t).z
      · exact False.elim (no ⟨_,v,a⟩)
      rfl
    cases g : (f (t+1)).y
    · rfl
    exact False.elim (no ⟨t+1,by rw [p.near,e,a];rfl,g⟩)
  have turn (t : Nat) : (f (t+1)).y=(!(f t).y) := by
    cases a : (f t).y
    · have c := stop (t+d) (by rw [p.flip,a];rfl)
      rw [show t+d+1=t+1+d by omega,p.flip] at c
      cases b : (f (t+1)).y
      · rw [b] at c;contradiction
      rfl
    exact stop t a
  have v := evenRun (a:=fun u => (f u).y) (s:=0) (fun u _ => turn u) p.even
  dsimp only at v
  rw [p.flip] at v
  cases a : (f 0).y <;> rw [a] at v <;> contradiction

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.West
