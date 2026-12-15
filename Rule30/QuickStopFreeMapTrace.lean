import Rule30.QuickStopFreeMapResult

/-! At each actual eleven-tick boundary read ten cells.
The first profile with a forced outcome settles the answer.
Every preceding boundary still admits both continuations
when conditioned only on its thirty-cell prefix. -/
namespace Rule30.Quick.Stop.Free.Port.Map
open Port.Queue (Stable)

def digit (x : Row) := (low x /2^20)%1024
def read (x : Row) (k : Nat) := digit (run x (11*k))
def settled (x : Row) (k : Nat) := !switch (read x k)

variable {x : Row} {i k : Nat}

theorem bound (x : Row) : digit x<1024 := Nat.mod_lt _ (by decide)

theorem readProfile (a : Primed x) : Profile x (digit x) := by
  obtain ⟨i,l,p⟩ := profile a
  have y := p.2.equal (d:=30) (by decide) (by decide)
  rw [Nat.mod_eq_of_lt (short l)] at y
  unfold key at y
  rw [show digit x=i by unfold digit;omega]
  exact p

theorem literal (x : Row) (k : Nat) {j : Nat} (l : j<10) :
    (read x k).testBit j=run x (11*k) (21+↑j) := by
  rw [read,digit,show 1024=2^10 by decide,←Agree.truncate _ _ _ l,
    ←Nat.testBit_add,low_bit _ (by omega),show (1:Int)+↑(j+20:Nat)=21+↑j by omega]

theorem before (a : Primed x) (h : ∀ j<k,settled x j=false) :
    ∀ j<k,issued x j=false := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro l
    have w := h j l
    simp [settled,switch] at w
    have v := readProfile (a.visit (k:=j) (fun p g => ih p g (by omega)))
    have q : choice x j=0 := (now v).trans w.2
    rw [issued,q];decide

theorem openAt (a : Primed x) (h : ∀ j≤k,settled x j=false) :
    Profile (run x (11*k)) (read x k) ∧
      ∃ y z : Row,∃ j : Int,∃ t : Nat,Profile y (read x k) ∧ Profile z (read x k) ∧
        31≤j ∧ j≤44 ∧ Rotor.Front.Pair.Compass.Queue.Flare.Copy.flip y j=z ∧
        t≤109 ∧ Loss y t ∧ Stable z := by
  have u := before (k:=k) a (fun j v => h j (by omega))
  have v : switch (read x k)=true := by simpa [settled] using h k (Nat.le_refl _)
  obtain ⟨y,z,j,t,r,s,l,g,_,m,e⟩ := pair (bound _) v
  exact ⟨readProfile (a.visit u),y,z,j,t,r,s,l,g,m,e⟩

theorem wait (a : Primed x) (h : ∀ j,settled x j=false) : Stable x := by
  intro t
  exact a.running (k:=t+1) (before a (fun j _ => h j)) (by omega)

theorem locked (a : Primed x) (h : First (settled x) k) (e : read x k=682) : Stable x := by
  have u := before a h.2
  have v : Profile (run x (11*k)) 682 := by rw [←e];exact readProfile (a.visit u)
  intro t
  by_cases l : t<11*k
  · exact a.running u l
  have m := frozen v (t-11*k)
  rw [←run_add,show 11*k+(t-11*k)=t by omega,idle,
    show (t-11*k)%11=t%11 by omega] at m
  exact m

theorem forecast (a : Primed x) (h : First (settled x) k) (e : read x k≠682) :
    Loss x (11*k+time (read x k)) := by
  have u := before a h.2
  have r := a.visit u
  have v : Profile (run x (11*k)) (read x k) := readProfile r
  have q : switch (read x k)=false := by simpa [settled] using h.1
  have p := fixed v (bound _) (by simp [fires,e,q])
  obtain ⟨j,b,d⟩ := (r.exact.2.2.2 _).mp ((p.2.1 _).mpr rfl)
  have g (m : Nat) : issued x (k+m)=issued (run x (11*k)) m := by
    rw [issued,issued,choice,choice,Nat.mul_add,run_add]
  have y : First (issued x) (k+j) := by
    refine ⟨by rw [g];exact b.1,?_⟩
    intro i l
    by_cases w : i<k
    · exact u _ w
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt w)
    rw [g]
    exact b.2 _ (by omega)
  refine loss a y ?_
  rw [d,arrival,arrival,choice,choice,Nat.mul_add 11 k j,run_add]
  omega

theorem decision (a : Primed x) :
    ¬recovers x ↔ ∃ k,First (settled x) k ∧ read x k≠682 := by
  constructor
  · intro z
    have n : ¬Stable x := fun h => z ⟨0,fun t _ => by rw [h t,h (t+11),period]⟩
    have y : ∃ j,settled x j=true := by
      apply Classical.byContradiction
      intro w
      exact n (wait a (fun j => Bool.eq_false_iff.mpr (fun g => w ⟨_,g⟩)))
    obtain ⟨j,h⟩ := earliest y
    exact ⟨j,h,fun e => n (locked a h e)⟩
  rintro ⟨k,h,e⟩
  exact (forecast a h e).2.2.2

end Rule30.Quick.Stop.Free.Port.Map
