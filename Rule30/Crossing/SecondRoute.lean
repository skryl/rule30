import Rule30.Crossing.SecondPass

/-!
A selectable time of arrival. For the initial receiver (1,v), load
(a,1). The first write is independent of v. The high bit at the second
write is v. Depending on a the changed value affects exactly one of
the two successive high writes to the next independent destination.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves
open Packet Plan.Packed Routing Strip
open Switch (Pair tap)

def alter (x : Row) (l r : Bool) :=
  tap (tap (run x 23) (-11) l) (-7) r

theorem alter_none (x : Row) : alter x false false = run x 23 := by
  funext j;simp [alter,tap]

theorem physical_edit (x : Row) (l r : Bool) :
    again x clean (l,r) = atSite (alter x l r) (-11) := by
  have e : second (wrote x clean) = dest x 23 := by
    rw [first_ordinary,second,dest,Connect.local_eq,← combine];rfl
  funext j
  simp only [again,e,Double.change,tap,dest,atSite,front,alter,
    show -11+j=(-7:Int) ↔ j=4 by omega,
    show -11+j=(-11:Int) ↔ j=0 by omega,
    show (-34+j: Int)+↑(23:Nat)= -11+j by omega]

theorem after_edit (x : Row) (l r : Bool) (t : Nat) (j : Int) :
    run (out x clean (l,r)) t j = run (alter x l r) (27+t) (-30+j) := by
  have e : out x clean (l,r) = atSite (run (alter x l r) 27) (-30) := by
    funext i
    rw [out,finish,physical_edit,atSite,front,PhaseReader.shift,atSite]
    congr 1;omega
  rw [e,PhaseReader.shift,run_add]

def router (a k : Bool) : Pair := if a then (true,!k) else (!k,true)

variable {x : Row} {a b v : Bool} {p : Pair} {ps : List Pair}

theorem forwarding (h : Ready x (true,v) ((a,true)::ps)) (l r : Bool) :
    Ready (out x clean (l,r)) (router a ((v ^^ r) && !l)) ps := by
  have t := (h.diagnostic clean (l,r)).2.2.2
  have z : dispatch (earlier (true,v) (a,true) clean)
      (later (true,v) (earlier (true,v) (a,true) clean) (l,r)) =
      router a ((v ^^ r) && !l) := by
    cases a <;> cases v <;> cases l <;> cases r <;> decide
  rw [z] at t
  exact t


theorem route (h : Ready x (true,v) ((a,true)::p::ps)) (l r : Bool) :
    let k := (v ^^ r) && !l
    let y := alter x l r
    run x 15 (-15) = false ∧ run x 23 (-7) = v ∧
    run y 27 (-64) = p.1 ∧ run y 27 (-60) = p.2 ∧
    run y 42 (-45) = ((!p.2) ^^ (!a && k)) ∧
    run y 50 (-37) = (p.2 ^^ (a && k)) := by
  have b := high h
  have z := forwarding h l r
  have u := z.pass.1.cells
  have e := high z
  have f (w : Bool) (k : Bool) :
      (w ^^ (router a k).1) = ((!w) ^^ (!a && k)) ∧
      (w ^^ (router a k).1 ^^ ((router a k).1 && (router a k).2)) =
        (w ^^ (a && k)) := by cases a <;> cases w <;> cases k <;> decide
  rw [(f _ _).2,(f _ _).1] at e
  simp only [preload,atSite,Int.add_zero,show (-34:Int)+4= -30 by decide] at u
  have z1 := after_edit x l r 0 (-34)
  have z2 := after_edit x l r 0 (-30)
  rw [show run (out x clean (l,r)) 0 = out x clean (l,r) from rfl,
    show (-30:Int)+(-34)= -64 by decide] at z1
  rw [show run (out x clean (l,r)) 0 = out x clean (l,r) from rfl,
    show (-30:Int)+(-30)= -60 by decide] at z2
  have h1 := (after_edit x l r 15 (-15)).symm.trans e.1
  have h2 := (after_edit x l r 23 (-7)).symm.trans e.2
  rw [show (27:Nat)+15=42 by decide,show (-30:Int)+(-15)= -45 by decide] at h1
  rw [show (27:Nat)+23=50 by decide,show (-30:Int)+(-7)= -37 by decide] at h2
  exact ⟨b.1,by simpa using b.2,z1.symm.trans u.1,z2.symm.trans u.2.2.2.2.1,h1,h2⟩

theorem actual (h : Ready x (true,v) ((a,true)::p::ps)) :
    run x 15 (-15) = false ∧ run x 23 (-7) = v ∧
    run x 50 (-64) = p.1 ∧ run x 50 (-60) = p.2 ∧
    run x 65 (-45) = ((!p.2) ^^ (!a && v)) ∧
    run x 73 (-37) = (p.2 ^^ (a && v)) := by
  have z := route h false false
  simp only [alter_none,← run_add,Bool.xor_false,Bool.not_false,Bool.and_true] at z
  exact z

/-- Flip only the site at tick 23, position -7. Exactly one high
reading changes in the following pair. The two preloads are equal. -/
theorem selected (h : Ready x (true,v) ((a,true)::p::ps)) :
    let y := alter x false true
    run y 27 (-64) = run x 50 (-64) ∧ run y 27 (-60) = run x 50 (-60) ∧
    run y 42 (-45) = (run x 65 (-45) ^^ !a) ∧
    run y 50 (-37) = (run x 73 (-37) ^^ a) ∧
    Same (out x clean (false,true)) (stage x 1) 0 := by
  obtain ⟨_,_,a1,a2,a3,a4⟩ := actual h
  obtain ⟨_,_,b1,b2,b3,b4⟩ := route h false true
  have e := (forwarding h false true).1
  have q := h.pass.2.2.2.1
  refine ⟨b1.trans a1.symm,b2.trans a2.symm,?_,?_,fun i hi => (e i hi).trans (q i hi).symm⟩
  · rw [b3,a3];generalize p.2=w
    cases w <;> cases a <;> cases v <;> decide
  · rw [b4,a4];generalize p.2=w
    cases w <;> cases a <;> cases v <;> decide

def Live (s : Pair) := s ≠ (false,false)

theorem live (s p : Pair) : Live (next s p) := by
  obtain ⟨u,v⟩ := s;obtain ⟨a,b⟩ := p
  unfold Live
  cases u <;> cases v <;> cases a <;> cases b <;> decide

theorem distinguish {s t : Pair} (hs : Live s) (ht : Live t) (ne : s ≠ t) (a : Bool) :
    next s (a,true) ≠ next t (a,true) := by
  obtain ⟨u,v⟩ := s;obtain ⟨c,d⟩ := t
  unfold Live at *
  revert hs ht ne
  cases a <;> cases u <;> cases v <;> cases c <;> cases d <;> decide

def selectors (as : List Bool) := as.map fun a => (a,true)

theorem through_selectors {s t : Pair} (hs : Live s) (ht : Live t)
    (ne : s ≠ t) (as : List Bool) :
    send s (selectors as) ≠ send t (selectors as) := by
  induction as generalizing s t with
  | nil => exact ne
  | cons a as ih =>
    exact ih (live _ _) (live _ _) (distinguish hs ht ne a)

theorem send_live {s : Pair} (hs : Live s) (xs : List Pair) : Live (send s xs) := by
  induction xs generalizing s with
  | nil => exact hs
  | cons p ps ih => exact ih (live _ _)

private theorem tests {s t : Pair} (hs : Live s) (ht : Live t) (ne : s ≠ t) (b : Bool) :
    (b ^^ s.1,b ^^ s.1 ^^ (s.1 && s.2)) ≠
    (b ^^ t.1,b ^^ t.1 ^^ (t.1 && t.2)) := by
  obtain ⟨u,v⟩ := s;obtain ⟨c,d⟩ := t
  unfold Live at *
  revert hs ht ne
  cases b <;> cases u <;> cases v <;> cases c <;> cases d <;> decide

/-- The changed second write is still detectable after any number
of intervening permutations chosen by independently loaded low bits. -/
theorem sustained (as : List Bool)
    (h : Ready x (true,v) ((a,true)::(selectors as ++ p::ps))) :
    let y := stage (stage x 1) as.length
    let z := stage (out x clean (false,true)) as.length
    Same z y 0 ∧
    (run z 15 (-15),run z 23 (-7)) ≠ (run y 15 (-15),run y 23 (-7)) := by
  have e := forwarding h false false
  have q := forwarding h false true
  rw [show out x clean (false,false) = stage x 1 from none x] at e
  have r := e.through (selectors as)
  have s := q.through (selectors as)
  rw [show (selectors as).length = as.length by simp [selectors]] at r s
  have ok (k : Bool) : Live (router a k) := by unfold Live;cases a <;> cases k <;> decide
  have d : router a ((v ^^ true) && !false) ≠ router a ((v ^^ false) && !false) := by
    cases v <;> cases a <;> decide
  have g := through_selectors (ok _) (ok _) d as
  refine ⟨fun i hi => (s.1 i hi).trans (r.1 i hi).symm,?_⟩
  rw [(high s).1,(high s).2,(high r).1,(high r).2]
  exact tests (send_live (ok _) _) (send_live (ok _) _) g p.2

end Rule30.PhaseReader.Memory.Route.Waves
