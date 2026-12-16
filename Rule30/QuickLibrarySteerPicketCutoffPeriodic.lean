import Rule30.QuickLibrarySteerPicketCutoffDistance

namespace Rule30.Quick.Seven.Library.Steer.Picket.Cutoff
open Vault Rim Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! A period need not be minimal. No consistency with the
western stock is assumed on the eastern tail. -/

def East (x : Row) (w p : Nat) :=
  0<p ∧ ∀i : Int,w≤i → x (i+p)=x i

def deadline (w p : Nat) := horizon (levels (w+7*p))

variable {x : Row} {i : Int} {n w p : Nat}

theorem East.many (e : East x w p) (l : w≤i) (k : Nat) :
    x (i+↑(k*p:Nat))=x i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Int.natCast_add,←Int.add_assoc,e.2 _ (by omega),ih]

theorem prior (e : East x w p) (f : Front x 0 i) : i<w+7*p := by
  by_cases l : i<w+7*p
  · exact l
  have a := e.1
  have q := e.many (i:=i-7*p) (by omega) 7
  rw [show i-7*p+↑(7*p:Nat)=i by omega] at q
  exact False.elim (different f (q.trans ((aligned f _ (by omega)).trans
    (space 0 _ _ (by omega)))))

theorem visits (h : Head x) (e : East x w p) (a : trip x n) :
    n<deadline w p := by
  rcases stock_or_front h with q|⟨i,f⟩
  · subst x
    exact False.elim (Bool.noConfusion ((stockQuiet n).symm.trans a.2))
  have u := prior e f
  exact observed h a ⟨i,by omega,different f⟩

theorem findLow (x : Row) (m : Nat) (q : ¬quiet x m) : ∃n<m,trip x n := by
  induction m with
  | zero => exact False.elim (q (fun k l => by omega))
  | succ m ih =>
    by_cases u : quiet x m
    · refine ⟨m,by omega,u,?_⟩
      cases r : run x (4*m) 2 with
      | false => rfl
      | true =>
        apply False.elim
        apply q
        intro i l
        by_cases a : i=m
        · rw [a,r]
        exact u i (by omega)
    obtain ⟨n,l,a⟩ := ih u
    exact ⟨n,by omega,a⟩

theorem trip_of_alarm (h : Head x) {t : Nat} (a : alarm x t) :
    ∃n,trip x n ∧ 4*n≤t := by
  have u : ¬quiet x (t+1) := fun q => h.beforeTrip q t (by omega) a
  obtain ⟨m,_,b⟩ := findLow _ _ u
  refine ⟨m,b,?_⟩
  by_cases l : 4*m≤t
  · exact l
  exact False.elim (h.beforeTrip b.1 t (by omega) a)

theorem first (h : Head x) (e : East x w p) (a : ∃t,alarm x t) :
    ∃n<deadline w p, trip x n ∧ alarm x (4*n) ∧ ∀t<4*n,¬alarm x t := by
  obtain ⟨t,b⟩ := a
  obtain ⟨n,q,_⟩ := trip_of_alarm h b
  exact ⟨n,visits h e q,q,h.first q⟩

theorem finite (h : Head x) (e : East x w p) :
    (∃t,alarm x t) ↔ ∃n<deadline w p, run x (4*n) 2=false := by
  constructor
  · intro a
    obtain ⟨n,l,q,_⟩ := first h e a
    exact ⟨n,l,q.2⟩
  rintro ⟨n,l,q⟩
  obtain ⟨m,_,a⟩ := findLow x (deadline w p)
    (fun d => Bool.noConfusion ((d n l).symm.trans q))
  exact ⟨_,(h.first a).1⟩

theorem forever (h : Head x) (e : East x w p) (a : quiet x (deadline w p)) :
    (∀t,¬alarm x t) ∧ ∀t,run x t 0=beat t := by
  have q (m : Nat) : quiet x m := by
    apply Classical.byContradiction
    intro d
    obtain ⟨n,_,b⟩ := findLow x m d
    exact Bool.noConfusion ((a _ (visits h e b)).symm.trans b.2)
  exact ⟨fun t => h.beforeTrip (q (t+1)) t (by omega),fun t => h.beats (q (t+1)) t (by omega)⟩

end Rule30.Quick.Seven.Library.Steer.Picket.Cutoff
