import Rule30.BobbinRelayShadowChain

/-!
Every prefix of every length on one physical orbit. All contacts
can be checked on a common later tick. The one-cell-per-value
intervention theorem is separate from ordinary evolution.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Shadow.Record
open RingScan Control
set_option Elab.async false

def copy (x : Tape) (u : Bool) (v : Tape) : Row :=
  fun j => row (marked x u v) (j-4)

theorem exactCopy (a b : Bool) (o : Program) (s : Tape) :
    copy (start a b o s) (a && b) s=run (row (start a b o s)) 4 := by
  funext j
  rw [copy,natural,←run_eq,saved,show j-4+↑(4:Nat)=j by omega]

theorem changed (a b : Bool) (o : Program) (s : Tape) (u : Bool) (v : Tape) (j : Int) :
    copy (start a b o s) u v j≠run (row (start a b o s)) 4 j ↔
      (j=0 ∧ u≠(a && b)) ∨ ∃ i, j=4-↑(latch i) ∧ v i≠s i := by
  rw [← exactCopy,copy,copy,row,row]
  by_cases z : j=0
  · subst j
    have e (i : Nat) : (0:Int)≠4-↑(latch i) := by unfold latch base;omega
    simp [marked,e]
  by_cases h : ∃ i, j=4-↑(latch i)
  · obtain ⟨i,hi⟩ := h
    have e : (-(j-4)).toNat=latch i := by unfold latch base at *;omega
    have off : ¬ j-4>0 := by unfold latch base at hi;omega
    rw [if_neg off,if_neg off,e,label,label]
    constructor
    · exact fun n => Or.inr ⟨i,hi,n⟩
    · rintro (n|⟨k,hk,e⟩)
      · exact False.elim (z n.1)
      have eq : k=i := by unfold latch base at *;omega
      rwa [eq] at e
  have off : ¬(30≤(-(j-4)).toNat ∧ ((-(j-4)).toNat-30)%32=9) := by
    intro e
    exact h ⟨((-(j-4)).toNat-30)/32,by unfold latch base;omega⟩
  have ne : (-(j-4)).toNat≠4 := by omega
  simp only [marked,if_neg off,if_neg ne,ne_eq,not_true_eq_false]
  exact ⟨False.elim,fun h' => h'.elim (fun a => z a.1) (fun ⟨i,e,_⟩ => h ⟨i,e⟩)⟩

theorem translate (x : Tape) (u : Bool) (v : Tape) (t : Nat) (j : Int) :
    run (row (marked x u v)) t j=run (copy x u v) t (j+4) := by
  induction t generalizing j with
  | zero => simp [run,copy]
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih,
      show j-1+4=j+4-1 by omega,show j+1+4=j+4+1 by omega]

def place (d n : Nat) : Int := ↑(clock d)-↑(base n-1:Nat)

theorem redirected (a b : Bool) (o : Program) (s : Tape) (u : Bool) (v : Tape)
    (d n : Nat) (room : base n ≤ d) :
    run (copy (start a b o s) u v) (clock d-4) (place d n)=fold o u v n := by
  have p : d < 2^d := Nat.lt_two_pow_self
  have big : 30≤base n := by unfold base;omega
  have h := observe (marked (start a b o s) u v) d 5 (base n-1)
    (by omega) (by omega)
  rw [atTime,Cascade.frame,Int.zero_add,translate,result,
    show date d 5=clock d-4 by unfold clock date;omega,
    show ↑(clock d-4:Nat)-↑(base n-1:Nat)+(4:Int)=place d n
      by unfold place clock;omega] at h
  exact h

theorem unedited (a b : Bool) (o : Program) (s : Tape)
    (d n : Nat) (room : base n ≤ d) :
    run (row (start a b o s)) (clock d) (place d n)=fold o (a && b) s n := by
  have h := redirected a b o s (a && b) s d n room
  have p : d < 2^d := Nat.lt_two_pow_self
  have l : 4≤clock d := by unfold base at room;unfold clock;omega
  rw [exactCopy,←run_add,Nat.add_sub_of_le l] at h
  exact h

theorem step (a b : Bool) (o : Program) (s : Tape) (n : Nat) :
    let x := row (start a b o s)
    run x (clock (base (n+1))) (place (base (n+1)) (n+1)) =
      act (o n) (run x (clock (base n)) (place (base n) n)) (run x 4 (4-↑(latch n))) := by
  have h := contact a b o s n
  rw [←run_eq] at h
  have c : run (row (start a b o s)) 4 (4-↑(latch n))=s n := h
  dsimp only
  rw [unedited _ _ _ _ _ _ (Nat.le_refl _),unedited _ _ _ _ _ _ (Nat.le_refl _),c,fold]

theorem order (n : Nat) : clock (base n)<clock (base (n+1)) := by
  have a := Nat.pow_le_pow_right (by decide : 0<2) (show base n+1 ≤ base (n+1) by rw [spacing];omega)
  rw [Nat.pow_succ] at a
  have b : 0 < 2^(base n) := Nat.pow_pos (by decide)
  unfold clock;omega

/-- A finite raw patch suffices for each finite program prefix. -/
def finite (a b : Bool) (o : Program) (s : Tape) (n : Nat) : Tape :=
  fun i => if i<base n then start a b o s i else false

theorem limited (a b : Bool) (o : Program) (s : Tape) (n d i : Nat)
    (space : base n≤d) (le : i≤n) :
    run (row (finite a b o s n)) (clock d) (place d i)=fold o (a && b) s i := by
  have eq := through (x:=finite a b o s n) (y:=start a b o s) (n:=base n)
    (fun _ l => if_pos l) (clock d) (base i-1) (by unfold base;omega)
  rw [←run_eq,←run_eq] at eq
  have u := unedited a b o s d i (by unfold base at *;omega)
  unfold place at *
  simpa only [atTime,Cascade.frame,Int.zero_add] using eq.trans (by
    simpa only [atTime,Cascade.frame,Int.zero_add] using u : atTime (start a b o s) (clock d) (base i-1)=_)

end Rule30.ForwardLoom.Bobbin.Relay.Shadow.Record
