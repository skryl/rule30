import Rule30.TwoRenewCompareGate

/-!
A gate-level check excludes the first-hit marker at every intermediate
tick, for arbitrary exteriors. Each exclusion uses only the cone inside
the proved input window for that turn.
-/
namespace Rule30.Two.Renewal.Compare
open Feedback Feedback.Five Feedback.Five.Latch Control Recurrent
open Packet Plan.Packed Stride Routing Routing.Op
open Feedback.Five.Latch.Once (pulse)

def Quiet (d : Device) := ∀ {x y : Row} {s : State}, d.Live x y s →
  ∀ t, t<13*d.cost → ¬pulse x t

theorem Quiet.seq {d e : Device} (a : Quiet d) (b : Quiet e) : Quiet (d.seq e) := by
  intro x y s h t l
  rw [Device.cost_seq] at l
  by_cases m : t<13*d.cost
  · exact a h.split.1 t m
  rw [show t=13*d.cost+(t-13*d.cost) by omega,Once.pulse,Marker.Kind.first.advance]
  exact b h.split.2 _ (by omega)

private def possible (z n : Nat) (j : Fin 13) : Bool :=
  let v := j.val
  let d := v+6*v/13
  let a := evolve z v
  decide (∀ i : Fin 12, d≤15+i.val → 15+i.val-d+2*v<n →
    Nat.testBit 2857 i.val=a.testBit (15+i.val-d))

private theorem necessary {x : Row} {n z : Nat} {j : Fin 13}
    (h : Has x (-19) n z) (v : pulse x j.val) : possible z n j=true := by
  apply decide_eq_true
  intro i w l
  have e := h.after (m:=n-2*j.val) j.val (by omega)
  change Has (run x j.val) (Marker.site j.val) 12 2857 at v
  rw [v i.val i.isLt,e _ (by omega),Marker.site]
  congr 1 <;> omega

private def absentChecks : List Nat → Dense.Steps → Nat → Nat → Bool
  | [],[],_,_ => true
  | q::qs,(m,_)::ps,n,a =>
    let z := join 1 19 q a
    decide (∀ j : Fin 13, possible z (19+n) j=false) &&
      absentChecks qs ps m (evolve z 13)
  | _,_,_,_ => false

set_option maxHeartbeats 10000000 in
private theorem screened (k : Part) (s : State) :
    absentChecks (codes k) (plans k s) 8 (packet s)=true := by
  decide +revert +kernel

private theorem excludes {s : State} {qs : List Nat} {ps : Dense.Steps}
    {x y : Row} {n a : Nat} (u : qs.all Dense.safe=true)
    (h : LeftEq x (Dense.load qs y)) (v : Has x 0 n a)
    (ok : Five.check s qs ps n a=true) (w : absentChecks qs ps n a=true)
    (t : Nat) (l : t<13*qs.length) : ¬pulse x t := by
  induction qs generalizing x ps n a t with
  | nil => simp at l
  | cons q qs ih =>
    cases ps with
    | nil => contradiction
    | cons mp ps =>
      rcases mp with ⟨m,p⟩
      rw [List.all_cons,Bool.and_eq_true] at u
      rw [Five.check,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
      rw [absentChecks,Bool.and_eq_true,decide_eq_true_eq] at w
      obtain ⟨f,g⟩ := readied (Dense.shielded u.1) h
      have z : Has x (-19) 19 q := f
      by_cases b : t<13
      · intro hit
        have r := necessary (j:=⟨t,b⟩) (z.append v) hit
        rw [w.1] at r
        contradiction
      have r := sound (z.append v) ok.1.2
      rw [ok.1.1] at r
      have e : LeftEq (frame x 1) (Dense.load qs y) := by
        intro i hi
        have d := g i hi
        change run x 13 (i+13-19)=_ at d
        rw [show i+13-19=i-6 by omega] at d
        exact d
      have j : Has (frame x 1) 0 m (evolve (join 1 19 q a) 13) := by
        intro i hi
        rw [r _ hi,frame]
        congr 1
        omega
      rw [List.length_cons] at l
      rw [show t=13*1+(t-13) by omega,Once.pulse,Marker.Kind.first.advance]
      exact ih u.2 e j ok.2 w.2 _ (by omega)

theorem op_quiet (k : Part) : Quiet (op k) := by
  intro x y s h t l
  exact excludes (safe k) h.base h.data (checked k s) (screened k s) t l

theorem bit_quiet (a b : Bool) : Quiet (bitGate a b) :=
  Quiet.seq (op_quiet 0) (Quiet.seq (op_quiet (index false a)) (op_quiet (index true b)))

end Rule30.Two.Renewal.Compare
