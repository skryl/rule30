import Rule30.DoubleRelayBypassRoute

/-!
Classify every later common test, including every tick between
launches. The incoming side and the parity of the preceding group
count jointly determine whether the instruction runs at all.
-/
namespace Rule30.Two.RelayBypass
open RelayBits (Stage gap slots up span parity result Prefix)
open RelayRuler (extent padding)
open Choice.Index (tag)

def contains (a : Stage) : ListStep → Prop
  | [] => True
  | (t,c)::cs => (c.pc=.branch → t=4 ∧ a.left=2*a.magnitude ∧ 0<a.left) ∧ contains a cs

private theorem member {a : Stage} {t : Nat} {c : Config PC} {xs : ListStep}
    (l : contains a xs) (v : find t xs=some c) (h : c.pc=.branch) :
    t=4 ∧ a.left=2*a.magnitude ∧ 0<a.left := by
  induction xs with
  | nil => contradiction
  | cons q xs ih =>
    obtain ⟨j,p⟩ := q
    rw [find] at v
    split at v
    · rename_i e;subst j
      have eq := Option.some.inj v;subst p
      exact l.1 h
    exact ih l.2 v

set_option maxHeartbeats 2200000 in
private theorem checked (a : Stage) (m g : Bool) :
    (source a m g).pc≠.branch ∧ contains a (trace a m g) := by
  cases a
  case' pair x y => cases x <;> cases y
  case' second r u => cases r <;> cases u
  all_goals
    cases m <;> cases g <;>
      simp [trace,labels,contains,times,Stage.times,Stage.initial,Stage.more,
        Stage.head,Stage.credit,Stage.payment,source,start,Stage.left,Stage.magnitude,
        Choice.select,config,Two.step,program,dec,inc,endPC,RelayRate.rate,Nat.mul_succ] <;> omega

theorem checkpoint_branch {d : Nat} {a : Stage} {g : Bool} {t : Nat} {c : Config PC}
    (v : checkpoint d a g t=some c) (h : c.pc=.branch) : t=4 ∧ a.left=2*a.magnitude ∧ 0<a.left := by
  rw [checkpoint] at v
  split at v
  · have e := Option.some.inj v;subst c;exact False.elim ((checked a _ g).1 h)
  exact member (checked a _ g).2 v h

def shared (z : Row) (b : Nat) := ∃ c, current z b=some c ∧ c.pc=.branch

def selected (d w : Nat) (u : Bool) := !(mode d w && (u ^^ parity w))

theorem condition {d n t : Nat} (l : n≤2*d) (p : 0<d) (u : Bool) :
    let a := Stage.locate d n
    (∃ c, checkpoint d a (u ^^ parity a.magnitude) t=some c ∧ c.pc=.branch) ↔
      t=4 ∧ ∃ w, Prefix d w ∧ n=2*w ∧ selected d w u=true := by
  dsimp only
  constructor
  · rintro ⟨c,q,h⟩
    obtain ⟨rfl,f,e⟩ := checkpoint_branch q h
    obtain ⟨v,r,s⟩ := RelayRuler.identify _ _ p l
    have k : Prefix d (Stage.locate d n).magnitude := by
      generalize Stage.locate d n=a at f e r v ⊢
      cases a
      case' pair i j => rw [Stage.raw] at r;contradiction
      case' collect r u => rw [Stage.left,Stage.magnitude] at f;omega
      case' done => rw [Stage.left] at e;omega
      all_goals exact v
    have a := k.bounds
    refine ⟨rfl,_,k,s.symm.trans f,?_⟩
    generalize j : (Stage.locate d n).magnitude=w at k a q f ⊢
    have b : Stage.locate d n=Stage.entry w := by
      rw [show n=2*w by omega];exact RelayRuler.begins k
    rw [b,entry_test _ _ a.1] at q
    split at q
    · contradiction
    rename_i e0;cases k0 : mode d w <;> simp [selected,k0] at e0 ⊢ <;> exact e0
  rintro ⟨rfl,w,h,rfl,x⟩
  have a := h.bounds
  rw [RelayRuler.begins h,Stage.entry_group _ a.1,entry_test _ _ a.1,
    if_neg (by cases k0 : mode d w <;> simp [selected,k0] at x ⊢ <;> exact x)]
  exact ⟨_,rfl,by cases u ^^ parity w <;> rfl⟩

variable {n t b : Nat}

theorem all (x y : Nat) (g e : Bool) (l : n<2*gap x y)
    (u : t<1040) (m : t≤1040*n+8) (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let d := gap x y
    shared (run (switched x y g e) (wait d n+t)) b ↔
      t=4 ∧ ∃ w, Prefix d w ∧ n=2*w ∧ selected d w (result x y g ^^ e)=true := by
  dsimp only [shared]
  rw [read x y g e l u m hb]
  exact condition (by omega) (by omega) _

theorem visit (x y j : Nat) (g e : Bool) (p : Prefix (gap x y) j) (l : j<gap x y)
    (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let d := gap x y
    let z := run (switched x y g e) (wait d (2*j))
    let r := result x y g ^^ e ^^ parity j
    let c := Choice.center (2*j) (padding x y)
    current z b=some (start j (mode d j) r) ∧
    View (start j (mode d j) r) z ∧
    current (run z 4) b=(if mode d j && r then none else some (branch j r)) ∧
    run z 4 (c+72)=r ∧ run z 4 (c+74)=r := by
  have h := p.bounds.1
  have a (t : Nat) (q : t≤4) := read x y g e (n:=2*j) (by omega)
    (t:=t) (by omega) (by omega) hb
  have r := a 0 (by decide)
  have s := a 4 (by decide)
  have v := live x y g e (n:=2*j) (by omega)
  have f := (v.test h).2.2
  obtain ⟨r0,z,_,w⟩ := v.align (w:=gap x y) (by omega) (by omega)
  have u := view z
  dsimp only at r s u ⊢
  rw [RelayRuler.begins p,checkpoint,Stage.entry_group _ h,if_pos rfl,entry_source _ _ _ h,Nat.add_zero] at r
  rw [RelayRuler.begins p,Stage.entry_group _ h,entry_test _ _ h,run_add] at s
  rw [← w,RelayRuler.begins p,Stage.entry_group _ h,entry_source _ _ _ h] at u
  exact ⟨r,u,s,f⟩

end Rule30.Two.RelayBypass
