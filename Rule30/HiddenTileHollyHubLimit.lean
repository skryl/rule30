import Rule30.HiddenTileHollyHubReach
import Rule30.Cascade

/-! An aligned Hub packet has an arbitrary eastern exterior. It
cannot hide an additional readout in that exterior, even for an
observer allowed arbitrarily many later one-cell interventions. -/
namespace Rule30.HiddenTile.Holly.Home.Hub

structure Same (x y : Row) : Prop where
  slots : ∀k,head x k=head y k ∧ waiting x k=waiting y k ∧ pending x k=pending y k
  admissions : ∀k,pin x k=pin y k
  west : ∀t s,s≤sensor → run x t s=run y t s
  vertical : ∀t,found x t ↔ found y t
  spatial : ∀t,detector.fires (run x t) ↔ detector.fires (run y t)

abbrev Edit := Nat × Bool

def restart (x : Row) (e : Edit) := run (change x e.1 e.2) 7306
def intervene (x : Row) (u : List Edit) := u.foldl restart x

theorem nextEdit (x : Row) (e : Edit) (u : List Edit) :
    intervene x (e::u)=intervene (restart x e) u :=
  List.foldl_cons (f:=restart) (a:=e) (b:=x) (l:=u)

def Equivalent (x y : Row) := ∀u,Same (intervene x u) (intervene y u)

variable {x y : Row} {i : Value} {p : Program} {n : Nat}

theorem equivalent (g : Ready x p n i) (a : Ready y p n i) : Equivalent x y := by
  intro u
  induction u generalizing x y n i with
  | nil =>
    change Same x y
    refine ⟨?_,samePins g a rfl,sameWestward g a rfl,
      fun t => (sameAlarm g a rfl t).2.1,fun t => (sameAlarm g a rfl t).2.2⟩
    intro k
    rw [(g.digits k).1,(a.digits k).1,(g.digits k).2.1,(a.digits k).2.1,
      (g.digits k).2.2,(a.digits k).2.2]
    exact ⟨rfl,rfl,rfl⟩
  | cons e u ih =>
    rw [nextEdit,nextEdit]
    have h (z : Row) (q : Ready z p n i) :
        Ready (restart z e) p (n+e.1+1) (shift (state (maps p) n i e.1) e.2) :=
      q.write e.1 e.2
    exact ih (h x g) (h y a)

theorem eight (r : Nat → Row) (v : Nat → Value) (h : ∀k,Ready (r k) p n (v k)) :
    ∃i j,i<j ∧ j≤8 ∧ Equivalent (r i) (r j) := by
  obtain ⟨i,j,d,e,f⟩ := Cascade.duplicate 8 (fun k => (v k).val) (fun k => (v k).isLt)
  have g : v i=v j := Fin.ext f
  exact ⟨i,j,d,e,equivalent (h i) (g.symm ▸ h j)⟩

theorem four (r : Nat → Row) (v : Nat → Value) (h : ∀k,Ready (r k) p n (v k)) :
    ∃i j,i<j ∧ j≤4 ∧ Equivalent (orbit (r i) 2) (orbit (r j) 2) := by
  obtain ⟨i,j,d,e,f⟩ := Cascade.duplicate 4 (fun k => (pos (v k)).val)
    (fun k => (pos (v k)).isLt)
  have g : pos (v i)=pos (v j) := Fin.ext f
  have b := sameSlots (h i) (h j) g 0
  rw [(h i |>.digits 2).1,(h i |>.digits 2).2.1,(h i |>.digits 2).2.2,
      (h j |>.digits 2).1,(h j |>.digits 2).2.1,(h j |>.digits 2).2.2] at b
  have g' : state (maps p) n (v i) 2=state (maps p) n (v j) 2 :=
    (by decide +kernel : ∀u w : Value, first u=first w ∧ second u=second w ∧
      third u=third w → u=w) _ _ b
  exact ⟨i,j,d,e,equivalent ((h i).after 2) (g'.symm ▸ (h j).after 2)⟩

end Rule30.HiddenTile.Holly.Home.Hub
