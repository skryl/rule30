import Rule30.HiddenTileHollySixteenTenCountEcho

/-! An unclocked vertical detector. A 4096-tick pattern at one
fixed column occurs precisely on empty-register visits. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Count
open Rotor.Front.Pair.Compass (stock bit)
open Fir (view)

def anchor (k : Nat) := period*k+653
def found (x : Row) (t : Nat) := ∀u,u<4096 → run x (t+u) sensor=beat 15 u
def rhythm (u : Nat) := stock (75+u) (-103-↑u)
def heard (i : State) (u : Nat) := if i=0 ∧ u=690 then false else rhythm u

variable {x y : Row} {i : State} {t k : Nat}

theorem blank (g : Present x (turn y) i) (v : Fin 10) :
    run x (512+v.val) sensor=false := by
  have a := (sent (y:=cold (arm 1070 (receiver y))) g).base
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

theorem quiet (g : Present x supply i) (k : Nat) (v : Fin 10) :
    run x (period*k+(512+v.val)) sensor=false := by
  rw [run_add]
  exact blank (ready g k) v

theorem hears (g : Present x supply i) (k u : Nat) (l : u≤10400) :
    run x (anchor k+u) sensor=heard (position i k) u := by
  have e := (launched (ready g k)).free.hears (j:= -103) (t:=u)
    (by unfold rail;omega) (by omega)
  rw [start,Fir.view_run,view,←run_add] at e
  rw [anchor,Nat.add_assoc,run_add]
  change run (run x (period*k)) (653+u) sensor=_ at e
  rw [e,heard,rhythm]
  simp only [marked,true_and]

theorem cyclic (j u : Nat) (e : j%101=u%101) : rhythm j=rhythm u := by
  rw [rhythm,rhythm,stock,stock]
  exact bit.same (by omega)

theorem normal (u : Nat) (e : u≠690) : beat 15 u=rhythm u := by
  rw [beat,if_neg (by omega)]
  rfl

theorem drop (i : State) (u : Nat)
    (a : heard i u=false) (b : heard i (u+101)=true) : i=0 ∧ u=690 := by
  rw [heard] at a b
  apply Decidable.byContradiction
  intro h
  rw [if_neg h,cyclic _ (u+101) (by omega)] at a
  rw [a] at b
  split at b <;> contradiction

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

private theorem lit : ∀d : Fin 101,∀u : Fin 10,
    (∀v : Fin 10,v≠u → rhythm (d.val+v.val)=false) → False := by decide +kernel

theorem anyHigh (s : Nat) : ∃u : Fin 10,beat 15 (s+u.val)=true := by
  apply Classical.byContradiction
  intro h
  let u : Fin 10 := ⟨(690-s)%10,by omega⟩
  apply lit ⟨s%101,by omega⟩ u
  intro v l
  have a : s+v.val≠690 := by
    intro e
    apply l
    apply Fin.ext
    dsimp [u]
    omega
  have z : beat 15 (s+v.val)=false := Bool.eq_false_iff.mpr fun e => h ⟨v,e⟩
  rw [normal _ a] at z
  exact (cyclic _ _ (by dsimp;omega)).trans z

theorem alignedDrop (g : Present x supply i) (h : found x t)
    (a : anchor k≤t+690) (l : t+791≤anchor k+10400) :
    t=anchor k ∧ position i k=0 := by
  let u := t+690-anchor k
  have q := h 690 (by decide)
  have b := h 791 (by decide)
  rw [show beat 15 690=false by decide,show t+690=anchor k+u by unfold u;omega,
    hears g _ _ (by unfold u;omega)] at q
  rw [show beat 15 791=true by decide,show t+791=anchor k+(u+101) by unfold u;omega,
    hears g _ _ (by unfold u;omega)] at b
  obtain ⟨p,e⟩ := drop _ _ q b
  exact ⟨by unfold u at e;omega,p⟩

theorem excluded (g : Present x supply i) (h : found x t)
    (a : t+690<anchor k) (l : anchor k≤t+4096) : False := by
  let s := period*k+512-t
  obtain ⟨u,v⟩ := anyHigh s
  unfold anchor at a l
  rw [←h _ (by unfold s;omega),
    show t+(s+u.val)=period*k+(512+u.val) by unfold s;omega,quiet g] at v
  contradiction

theorem decode (g : Present x supply i) (t : Nat) :
    found x t ↔ ∃k,t=anchor k ∧ stops i ∧ deadline i≤k := by
  constructor
  · intro h
    let k := (t+690-653)/period
    have z : anchor k≤t+690 ∧ t+690<anchor (k+1) := by unfold k anchor period;omega
    have l : t+791≤anchor k+10400 := by
      apply Decidable.byContradiction;intro b
      exact excluded g h z.2 (by unfold anchor period at *;omega)
    obtain ⟨a,b⟩ := alignedDrop g h z.1 l
    exact ⟨k,a,(empty _ _).mp b⟩
  rintro ⟨k,rfl,e⟩ j l
  rw [hears g _ _ (by omega),(empty _ _).mpr e,heard,beat,rhythm]
  simp

theorem appears (g : Present x supply i) : (∃t,found x t) ↔ stops i := by
  constructor
  · rintro ⟨t,u⟩
    obtain ⟨_,_,v,_⟩ := (decode g t).mp u
    exact v
  intro h
  exact ⟨anchor (deadline i),(decode g _).mpr ⟨_,rfl,h,Nat.le_refl _⟩⟩

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Count
