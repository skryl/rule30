import Rule30.LampStopInput

/-!
A single earlier input change reaches every subsequent control write
and the turn decision. The same comparison suppresses the one-column
alarm for all time, including windows across the change.
-/
namespace Rule30.LampStop.Operand
open Quick.Seven.Library.Steer Quick.Seven.Library.Steer.Motor
open Quick.Seven.Library.Steer.Motor.Signal
set_option Elab.async false

variable {x : Row} {j : Int} {w n m : Nat}

def tick (x : Row) (j : Int) (m : Nat) :=
  11*m + date (run x (11*m)) (j+↑m)

theorem time (x : Row) (j : Int) (m : Nat) :
    tick x j m=11*m+9 ∨ tick x j m=11*m+10 := by
  have p := slots (run x (11*m)) (j+↑m)
  unfold tick
  omega

/-- One high on the same relative site on every possible comparison. -/
def copy (x : Row) (j : Int) (m : Nat) : Film :=
  let t := tick x j m
  fun u => if u<t then run x u else run (put (run x t) (j+↑m) true) (u-t)

theorem atTick (x : Row) (j : Int) (m : Nat) (k : Int) :
    copy x j m (tick x j m) k =
      if k=j+↑m+33 then true else run x (tick x j m) k := by
  unfold copy
  rw [if_neg (by omega),Nat.sub_self]
  rfl

theorem use (h : Ready x j w) (far : 19≤j) (on : heard x)
    (l : live w (m+1)) :
    let t := tick x j m
    let p := j+↑m+33
    run x t p=false ∧
    (run x (t-1) p=true ∨ run x (t-3) p=true ∨ run x (t-5) p=true) ∧
    Present (copy x j m (11*(m+1))) (j+↑(m+1:Nat)) true := by
  have r := (h.passes far (n:=m) (fun k hk => l k (by omega))).1
  have miss : trigger (word w m)=false := Bool.eq_false_iff.mpr (l m (by omega))
  have y := allows h far on l
  rw [Nat.mul_succ,run_add] at y
  have s := slots (run x (11*m)) (j+↑m)
  have g := closes r miss
  dsimp only
  constructor
  · rw [tick,run_add]
    exact low r miss y (by omega)
  constructor
  · have a := recent r
    rw [←run_add,←run_add,←run_add] at a
    have shift (k : Nat) (le : k≤5) :
        tick x j m-k=11*m+(date (run x (11*m)) (j+↑m)-k) := by
      unfold tick
      omega
    rw [shift 1 (by decide),shift 3 (by decide),shift 5 (by decide)]
    exact a
  unfold copy tick
  rw [if_neg (by omega),run_add,show j+↑(m+1:Nat)=j+↑m+1 by omega,
    show 11*(m+1)-(11*m+date (run x (11*m)) (j+↑m))=
      11-date (run x (11*m)) (j+↑m) by omega]
  exact g

theorem after (x : Row) (j : Int) {t : Nat} (le : 11*(m+1)≤t) :
    copy x j m t = run (copy x j m (11*(m+1))) (t-11*(m+1)) := by
  have q := time x j m
  unfold copy
  rw [if_neg (by omega),if_neg (by omega),←run_add,
    show 11*(m+1)-tick x j m+(t-11*(m+1))=t-tick x j m by omega]

theorem intact (h : Ready x j w) (far : 19≤j) (on : heard x)
    (l : live w (m+1)) :
    (∀ t, copy x j m t 0=run (wall j) t 0) ∧
    (∀ t, ¬hit (copy x j m) t) := by
  have same (t : Nat) (le : t<11*(m+1)) : run x t 0 = run (wall j) t 0 :=
    untouched (j:=j) (fun i _ => h.head.rail i (by omega))
      (fun _ _ => (h.passes far l).2 _ (by omega)) 0 (by decide)
  have fixed (t : Nat) : copy x j m t 0=run (wall j) t 0 := by
    by_cases a : t<tick x j m
    · have u := time x j m
      unfold copy
      rw [if_pos a,same t (by omega)]
    by_cases b : t<11*(m+1)
    · have u := time x j m
      have r : copy x j m t 0 = run (run x (tick x j m)) (t-tick x j m) 0 := by
        unfold copy
        rw [if_neg a]
        exact light_cone (fun i lo hi => if_neg (by omega))
      rw [r,←run_add,Nat.add_sub_of_le (by omega),same _ b]
    have q := (use h far on l).2.2
    rw [after x j (by omega),shield q (by omega) _ _ (by decide),run_wall,run_wall,
      wall,wall,base,base]
    congr 2
    omega
  refine ⟨fixed,?_⟩
  intro t e
  apply plateQuiet j t
  unfold hit at e
  rwa [fixed,fixed,fixed] at e

theorem reaches (h : Ready x j w) (far : 19≤j) (on : heard x)
    (l : live w (m+1)) (n : Nat) (le : m+1≤n) :
    Present (copy x j m (11*n)) (j+↑n) true := by
  have r := (use h far on l).2.2.repeat (n-(m+1))
  simp only [dur,move,↓reduceIte,Int.one_mul] at r
  rw [after x j (by omega),show 11*n-11*(m+1)=11*(n-(m+1)) by omega,
    show j+↑n=j+↑(m+1:Nat)+↑(n-(m+1):Nat) by omega]
  exact r

/-- Both opportunities at every later site are high after a single
change. This holds even past the time of the original decision. -/
theorem later (h : Ready x j w) (far : 19≤j) (on : heard x)
    (l : live w (m+1)) (n : Nat) (le : m<n) :
    copy x j m (11*n+9) (j+↑n+33)=true ∧
    copy x j m (11*n+10) (j+↑n+33)=true := by
  have r := raised (reaches h far on l n le)
  unfold copy at r ⊢
  have t := time x j m
  rw [if_neg (by omega),←run_add,←run_add] at r
  rw [if_neg (by omega),if_neg (by omega),
    show 11*n+9-tick x j m=11*n-tick x j m+9 by omega,
    show 11*n+10-tick x j m=11*n-tick x j m+10 by omega]
  exact r

theorem influence (h : Ready x j w) (far : 19≤j) (on : heard x) (l : live w (n+1)) :
    ∃ p, Restore (run x (11*n)) (j+↑n) p ∧
      ∀ m≤n, copy x j m (11*(n+1)) p ≠ run x (11*(n+1)) p := by
  obtain ⟨p,e,a⟩ := path h far on l
  refine ⟨p,e,?_⟩
  intro m le
  have b : live w (m+1) := fun i hi => l i (by omega)
  have q := reaches h far on b (n+1) (by omega)
  have r := carrier h far b (n+1) (by omega)
  have eq (i : Nat) (lt : i<32) :
      copy x j m (11*(n+1)) (j+↑(n+1:Nat)+↑i) =
      trial x j m (11*(n+1)) (j+↑(n+1:Nat)+↑i) :=
    (q.window i lt).symm.trans (r.window i lt)
  rcases e.1 with known|known
  · rw [show p=j+↑(n+1:Nat)+↑(30:Nat) by omega,eq _ (by decide)]
    rw [←show p=j+↑(n+1:Nat)+↑(30:Nat) by omega]
    exact a m le
  rw [show p=j+↑(n+1:Nat)+↑(31:Nat) by omega,eq _ (by decide)]
  rw [←show p=j+↑(n+1:Nat)+↑(31:Nat) by omega]
  exact a m le

theorem turnOff (h : Ready x j w) (far : 19≤j) (l : live w n)
    (turn : done (word w n)) :
    let t := 11*(n+1)
    let p := j+↑n+27
    run x t p=true ∧ ∀ m<n, copy x j m t p=false := by
  refine ⟨(decision h far l turn).1,?_⟩
  intro m le
  have on : heard x := (exactSignal h far).mpr ⟨n,turn⟩
  have q := reaches h far on (m:=m) (fun k hk => l k (by omega)) (n+1) (by omega)
  have a := q.window 26 (by decide)
  rw [show j+↑(n+1:Nat)+↑(26:Nat)=j+↑n+27 by omega] at a
  exact a.symm

end Rule30.LampStop.Operand
