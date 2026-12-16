import Rule30.TrackQuorumDuetResult

/-! Sharp decision bands measured in cyclic-tag steps.
The constant j is the *encoded* first counter of the Twin interpreter.
The comparison uses ordinary Rule 30 ticks. -/
namespace Rule30.TrackQuorum.Duet
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open TrackPairRead.Serial (proposal markSize)
open TrackPairRead (fits)
open DoubleRelay.Bobbin
open Weave.Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

theorem lengthSplit (v : Word) (h : 0<(proposal v).length) :
    v.length=unary v+(proposal v).length+1 := by
  induction v with
  | nil => contradiction
  | cons b v ih =>
    cases b
    · rw [List.length_cons,unary,proposal,ih h];omega
    simp [unary,proposal]

theorem nameLength (z : Word) (h : 0<(candidate z).length) :
    index z+(candidate z).length+2≤z.length := by
  have a := lengthSplit (proposal z) h
  have b := lengthSplit z (by omega)
  unfold index candidate
  omega

variable {p : CTS.Program} (f : Family p)

def limit (p : CTS.Program) (j n : Nat) := (panel p).P*2^(5*(j+n+2)+1)

theorem band {z : Word} (l : ready f z) :
    (panel p).P*2^(5*z.length)≤due f z ∧ due f z<(panel p).P*2^(5*z.length+1) := by
  obtain ⟨a,b⟩ := markSize z
  have d : delay (f.tape (index z)) (f.rank (index z))<2^(4*z.length) :=
    Nat.lt_of_lt_of_le (range _ _) (Nat.pow_le_pow_right (by decide) l)
  rw [due,strobe,place,show 5*z.length+1=z.length+1+4*z.length by omega,
    show 5*z.length=z.length+4*z.length by omega,Nat.pow_add,Nat.pow_add]
  refine ⟨Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ a)
    (Nat.le_add_right _ _)),Nat.mul_lt_mul_of_pos_left ?_ ((panel p).e.positive _)⟩
  have g := Nat.mul_le_mul_right (2^(4*z.length)) b
  rw [Nat.succ_mul] at g
  omega

theorem timed (j n : Nat) (r : f.rank j+2≤3*(f.tape j).length) :
    (∃u,u+1<limit p j n ∧ hit f (row p (f.tape j)) u) ↔
      ∃k,k≤n ∧ CTS.halted (iterateSource CTS.next (CTS.initial p (f.tape j)) k) := by
  have len {h : Word} (g : fits (CTS.initial p (f.tape j)) h) :
      (f.tape j).length≤h.length := by
    change h=f.tape j++_ at g
    have v := congrArg List.length g
    rw [List.length_append] at v;omega
  constructor
  · rintro ⟨u,l,g⟩
    obtain ⟨d,e,a⟩ := (report f j u).mp g
    have b := (band f d.1).1
    rw [←d.2] at b
    have t : 2^(5*(tag p (u+1)).length)<2^(5*(j+n+2)+1) :=
      Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt b l)
    have v : 5*(tag p (u+1)).length<5*(j+n+2)+1 := by
      by_cases w : 5*(tag p (u+1)).length<5*(j+n+2)+1
      · exact w
      exact False.elim (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) (by omega)) t)
    have c := len a
    have q := nameLength (tag p (u+1)) (by omega)
    obtain ⟨k,h,x⟩ := TrackPairRead.sound _ _ a
    exact ⟨k,by omega,x⟩
  rintro ⟨k,l,a⟩
  obtain ⟨h,c,g⟩ := TrackPairRead.solution _ _ a
  let z := pack j h 0
  obtain ⟨e,b,t⟩ := unpacked j h 0
  have x := len g
  have d : ready f z := by rw [ready];unfold z;rw [e,t];omega
  obtain ⟨u,w⟩ := canonical f z d
  have v := late f z
  refine ⟨due f z-1,?_,?_⟩
  · rw [Nat.sub_add_cancel (by omega)]
    exact Nat.lt_of_lt_of_le (band f d).2 (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (by unfold z;omega)))
  rw [report,Nat.sub_add_cancel (by omega)]
  exact ⟨w,by rw [u,e],by rw [u,b];exact g⟩

theorem rankBound {n : Nat} (p : Program (Fin n)) (q : Fin n) (j : Nat) :
    (family p q).rank j+2≤3*((family p q).tape j).length := by
  obtain ⟨v,e⟩ := bankPrefix p q j j (Nat.le_refl _)
  change rank p q j+2≤3*(tape p q j).length
  rw [rank,tape,Track.Twin.input,Weave.length,e,List.length_append,List.length_cons]
  omega

theorem fixed (M : Two.CM.Table) (s : Two.CM.State) (n : Nat) :
    let p := Track.Twin.Fixed.program
    let j := Universal.number (Two.CM.program M) (Two.CM.start M s)
    let w := Track.Twin.Fixed.seed (Two.CM.program M) (Two.CM.start M s)
    (∃u,u+1<limit p j n ∧ double (row p w) u) ↔
      ∃k,k≤n ∧ CTS.halted (iterateSource CTS.next (CTS.initial p w) k) :=
  timed (family Universal.program Universal.entry)
    (Universal.number (Two.CM.program M) (Two.CM.start M s)) n (rankBound ..)

end Rule30.TrackQuorum.Duet
