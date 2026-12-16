import Rule30.HiddenTileHollySixteenTenTagQuadRun

/-! The same bit locations and the same local alarm work for
every instruction stream, including aperiodic ones. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Quad.Stream
open Fir (view)
open Count (anchor found heard rhythm drop anyHigh)
open Rule30.Packet (Has)

variable {x y v : Row} {i a : State} {t k : Nat} {f : Feed} {r s : Active}

theorem signal (g : Present x (turn f k y) i) :
    run x 1343 sensor=decide (i≠0) := by
  have e := (launched g).free.hears (j:= -103) (t:=690) (by unfold rail;omega) (by omega)
  rw [start,Fir.view_run,view,←run_add] at e
  change run x 1343 sensor=_ at e
  rw [e]
  exact (by decide +kernel : ∀j : State,
    (if (-103:Int)= -103 ∧ key j=15 ∧ (690:Nat)=690 then false
      else Rotor.Front.Pair.Compass.stock (75+690) (-103-↑(690:Nat)))=decide (j≠0)) i

theorem other (g : Present x (turn f k y) i) (h : Present v (turn f k y) a)
    (l : t≤13263) (d : t≠1343) : run x t sensor=run v t sensor := by
  by_cases p : t<653
  · apply light_cone
    intro j _ r
    unfold sensor at r
    rw [g.base _ (by omega),h.base _ (by omega)]
  have e := (launched g).same (launched h) (t:=t-653) (by omega) (by omega)
  rw [start,start,Fir.view_run,Fir.view_run,view,view,←run_add,←run_add,
      show 653+(t-653)=t by omega] at e
  exact e

theorem alarm (g : Present x (supply f 0) (record r)) (k : Nat) :
    run x (monitor k) sensor=false ↔ queue f r k=[] := by
  rw [monitor,run_add,show (13263:Nat)=period by rfl,signal (ready g k),←empty]
  simp

theorem trace (g : Present x (supply f 0) (record r)) (h : Present v (supply f 0) (record s)) (t : Nat) :
    run x t sensor≠run v t sensor ↔
      ∃k,t=monitor k ∧ (queue f r k=[] ↔ queue f s k≠[]) := by
  by_cases q : ∃k,t=monitor k
  · obtain ⟨k,rfl⟩ := q
    have e := alarm g k
    have f := alarm h k
    constructor
    · intro d
      refine ⟨k,rfl,?_⟩
      simp only [ne_eq,←e,←f]
      cases p : run x (monitor k) sensor <;> cases r : run v (monitor k) sensor <;> simp_all
    rintro ⟨u,p,b⟩
    have a : u=k := by unfold monitor at p;omega
    subst u
    intro d
    rw [d] at e
    simp only [ne_eq,←e,←f] at b
    exact (iff_not_self b)
  have z : ¬∃k,t=monitor k ∧ (queue f r k=[] ↔ queue f s k≠[]) :=
    by rintro ⟨k,e,_⟩;exact q ⟨k,e⟩
  rw [iff_false_intro z,iff_false]
  intro ne;apply ne
  let k := t/period
  let u := t%period
  have e : t=period*k+u := (Nat.div_add_mod _ _).symm
  have d : u≠1343 := by intro b;apply q;exact ⟨k,by rw [e,b];rfl⟩
  rw [e,run_add,run_add v]
  exact other (ready g k) (ready h k) (by unfold u period;omega) d

theorem blank (g : Present x (turn f k y) i) (v : Fin 10) :
    run x (512+v.val) sensor=false := by
  have a := (sent (y:=cold (arm 1070 (receiver f k y))) g).base
  let r := 499+v.val
  let j : Int := -743
  have e : run (Recurrent.frame x 1) r j=run (fun _ => false) r j := by
    apply light_cone
    intro k b c
    unfold j r at b c
    rw [a _ (by omega),cold,if_neg (by omega)]
  have b (m : Nat) (u : Int) : run (fun _ => false) m u=false := by
    induction m generalizing u with
    | zero => rfl
    | succ m ih => rw [run,Rule30.step,ih,ih,ih];rfl
  have f : Recurrent.frame x 1=view (run x 13) (-6) := by
    funext u;rw [Recurrent.frame,view];congr 1;omega
  rw [b,f,Fir.view_run,view,←run_add,show 13+r=512+v.val by unfold r;omega] at e
  exact e

theorem quiet (g : Present x (supply f 0) (record r)) (k : Nat) (v : Fin 10) :
    run x (period*k+(512+v.val)) sensor=false := by
  rw [run_add]
  exact blank (ready g k) v

theorem hears (g : Present x (supply f 0) (record r)) (k u : Nat) (l : u≤10400) :
    run x (anchor k+u) sensor=heard (position f r k) u := by
  have e := (launched (ready g k)).free.hears (j:= -103) (t:=u)
    (by unfold rail;omega) (by omega)
  rw [start,Fir.view_run,view,←run_add] at e
  rw [anchor,Nat.add_assoc,run_add]
  change run (run x (period*k)) (653+u) sensor=_ at e
  rw [e,heard,rhythm]
  simp only [marked,true_and]

theorem alignedDrop (g : Present x (supply f 0) (record r)) (h : found x t)
    (a : anchor k≤t+690) (l : t+791≤anchor k+10400) :
    t=anchor k ∧ position f r k=0 := by
  let u := t+690-anchor k
  have q := h 690 (by decide)
  have b := h 791 (by decide)
  rw [show beat 15 690=false by decide,show t+690=anchor k+u by unfold u;omega,
    hears g _ _ (by unfold u;omega)] at q
  rw [show beat 15 791=true by decide,show t+791=anchor k+(u+101) by unfold u;omega,
    hears g _ _ (by unfold u;omega)] at b
  obtain ⟨p,e⟩ := drop _ _ q b
  exact ⟨by unfold u at e;omega,p⟩

theorem excluded (g : Present x (supply f 0) (record r)) (h : found x t)
    (a : t+690<anchor k) (l : anchor k≤t+4096) : False := by
  let s := period*k+512-t
  obtain ⟨u,v⟩ := anyHigh s
  unfold anchor at a l
  rw [←h _ (by unfold s;omega),
    show t+(s+u.val)=period*k+(512+u.val) by unfold s;omega,quiet g] at v
  contradiction

theorem alarmStarts (g : Present x (supply f 0) (record r)) (t : Nat) :
    found x t ↔ ∃k,t=anchor k ∧ queue f r k=[] := by
  constructor
  · intro h
    let k := (t+690-653)/period
    have z : anchor k≤t+690 ∧ t+690<anchor (k+1) := by unfold k anchor period;omega
    have l : t+791≤anchor k+10400 := by
      apply Decidable.byContradiction;intro b
      exact excluded g h z.2 (by unfold anchor period at *;omega)
    obtain ⟨a,b⟩ := alignedDrop g h z.1 l
    exact ⟨k,a,(empty _ _ _).mp b⟩
  rintro ⟨k,rfl,e⟩ j l
  rw [hears g _ _ (by omega),(empty _ _ _).mpr e,heard,beat,rhythm]
  simp

theorem appears (g : Present x (supply f 0) (record r)) :
    (∃t,found x t) ↔ ∃k,queue f r k=[] := by
  constructor
  · rintro ⟨t,u⟩
    obtain ⟨k,_,v⟩ := (alarmStarts g t).mp u
    exact ⟨k,v⟩
  rintro ⟨k,h⟩
  exact ⟨anchor k,(alarmStarts g _).mpr ⟨_,rfl,h⟩⟩

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Quad.Stream
