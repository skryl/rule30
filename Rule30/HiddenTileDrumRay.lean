import Rule30.HiddenTileDrumSeed

/-! A periodic right-moving source cannot end a long passing
prelude directly on its tap unless the period is divisible by 91.
The path before that endpoint can be arbitrary. -/
namespace Rule30.HiddenTile.Drum

def RayPeriod (x : Row) (r : Int) (p : Nat) :=
  ∀ t, run x (t+p) (r+↑(t+p))=run x t (r+↑t)

def witness (v : Nat) :=
  (0x4411044308867600f000000a84030886508821000e63142208800398e5030220000608403088610882100ce110c2208860398f90024100000
    >>> (5*v))%32

set_option maxHeartbeats 2000000 in
theorem collision : ∀ v : Fin 91, v.val≠0 →
    let u := witness v.val
    u<91 ∧ field u (-1)=false ∧ field (u+v.val) (-1)=false ∧
      field u 0≠field (u+v.val) 0 := by decide +kernel

theorem congruent {t u : Nat} {i j : Int} (e : (↑t+7*i)%91=(↑u+7*j)%91) :
    field t i=field u j := by
  rw [field,field,show t%7=u%7 by omega]
  exact repeatLane _ (by omega)

variable {x : Row} {a : Path} {s t p : Nat}

theorem Until.distance (h : Until x a t) (l : s≤t) :
    (↑(a t):Int)-↑t≤↑(a s)-↑s := by
  induction t with
  | zero => rw [show s=0 by omega];omega
  | succ t ih =>
    by_cases m : s=t+1
    · rw [m];omega
    have r := ih ⟨h.1,fun i q => h.2 i (by omega)⟩ (by omega)
    have d := (h.2 t (by omega)).1
    omega

theorem Until.atRay (h : Until x a t) (l : s<t) {r : Int} (v : r=↑(a t)-↑t)
    (g : field s (r+↑s-1)=false) :
    run x s (r+↑s)=field s (r+↑s) := by
  have d := h.distance (Nat.le_of_lt l)
  have c := h.distance (s:=s+1) l
  by_cases q : r+↑s<↑(a s)
  · have k : Until x a s := ⟨h.1,fun i z => h.2 i (by omega)⟩
    exact k.cut _ q
  rw [show r+↑s=↑(a s) by omega] at g ⊢
  exact (h.2 _ l).2.1 (by omega) g

theorem Until.obstruction (h : Until x a t) (cycle : RayPeriod x (↑(a t)-↑t) p)
    (modulus : p%91≠0) : t<p+91 := by
  apply Classical.byContradiction
  intro long
  let r : Int := ↑(a t)-↑t
  let v := (8*p)%91
  let u := witness v
  have w : v≠0 := by unfold v;omega
  obtain ⟨l,f,g,m⟩ := collision ⟨v,by unfold v;omega⟩ w
  change u<91 at l
  change field u (-1)=false at f
  change field (u+v) (-1)=false at g
  change field u 0≠field (u+v) 0 at m
  let s := (57*(↑u-7*r)%91).toNat
  have y : s<91 := by unfold s;omega
  have z : (↑s+7*(r+↑s))%91=(↑u:Int)%91 := by unfold s;omega
  have a1 : field s (r+↑s-1)=false := (congruent (by omega)).trans f
  have a2 : field (s+p) (r+↑(s+p)-1)=false :=
    (congruent (by unfold v;omega)).trans g
  have c := cycle s
  change run x (s+p) (r+↑(s+p))=run x s (r+↑s) at c
  rw [h.atRay (by omega) rfl a1,h.atRay (by omega) rfl a2] at c
  exact m ((congruent (by omega)).trans (c.symm.trans (congruent (by unfold v;omega))))

theorem Until.bound (h : Until x a t) (cycle : RayPeriod x (↑(a t)-↑t) p)
    (nonzero : 0<p) (active : field t (↑(a t)-1)=false)
    (change : run x t (a t)≠field t (a t)) : t<p+91 := by
  by_cases m : p%91≠0
  · exact h.obstruction cycle m
  by_cases early : t<p
  · omega
  let r : Int := ↑(a t)-↑t
  have g : field (t-p) (r+↑(t-p)-1)=false :=
    (congruent (by unfold r;omega)).trans active
  have c := cycle (t-p)
  change run x (t-p+p) (r+↑(t-p+p))=run x (t-p) (r+↑(t-p)) at c
  rw [show t-p+p=t by omega,show r+↑t=↑(a t) by unfold r;omega,
    h.atRay (by omega) rfl g] at c
  exact False.elim (change (c.trans (congruent (by omega))))

end Rule30.HiddenTile.Drum
