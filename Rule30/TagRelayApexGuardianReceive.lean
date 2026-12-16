import Rule30.TagRelayApexGuardianRead
import Rule30.TagRelayApexLossDetect

/-! Full erasure produces true silence. The autonomous sender then
regenerates the packet from a different physical landing. -/
namespace Rule30.TagRelay.Apex.Guardian
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Siren (position)
open Rotor.Front.Pair.Compass.Siren (flag)
open Rule30.Packet (Has)

variable {x : Row} {i : Nibble}

private theorem silent (g : Prepared x i) (h : i∈Siren.Source.seeds)
    (e : Faults) (n j : Nat) (a : 22≤j) (b : j≤422) :
    trial x e (visit*n+j) sensor=false := by
  rw [column g h e n (by omega)]
  have u : ∀r : Fin 423,22≤r.val → Fixed.startup.testBit r.val=false := by decide +kernel
  have k : Fixed.baseline j=false := by
    rw [Fixed.baseline,if_pos (by omega)]
    exact u ⟨j,by omega⟩ a
  rw [profile]
  split
  · rw [Loss.missed,if_neg (by omega),k]
  rw [Fixed.tone,if_neg (by omega),k]

theorem within (g : Prepared x i) (h : i∈Siren.Source.seeds)
    (e : Faults) (dense hit : Bool) (n t : Nat) (l : t<visit) :
    Loss.Detect.test 8 dense hit (trial x e) (visit*n+t) ↔
      arriving (position i n) (e n)=5 ∧ decide (e n=.nick)=hit ∧
        t=(if hit then 2104 else 2109) := by
  apply Loss.Detect.exactly (d:=14095) (by decide) (by decide) (by decide) _ _ l
  · exact fun _ r => column g h e n r
  intro j a b
  rw [←Nat.mul_succ]
  exact silent g h e (n+1) j a b

theorem classified (g : Prepared x i) (h : i∈Siren.Source.seeds)
    (e : Faults) (dense hit : Bool) (t : Nat) :
    Loss.Detect.test 8 dense hit (trial x e) t ↔
      ∃n,t=visit*n+(if hit then 2104 else 2109) ∧
        arriving (position i n) (e n)=5 ∧ decide (e n=.nick)=hit := by
  constructor
  · intro p
    have b := Nat.div_add_mod t visit
    have a := (within g h e dense hit (t/visit) (t%visit)
      (Nat.mod_lt _ (by decide))).mp (by rwa [b])
    rw [a.2.2] at b
    exact ⟨_,b.symm,a.1,a.2.1⟩
  rintro ⟨n,rfl,a,b⟩
  exact (within g h e dense hit n _ (by cases hit <;> decide)).mpr ⟨a,b,rfl⟩

theorem detected (g : Prepared x i) (h : i∈Siren.Source.seeds)
    (e : Faults) (dense : Bool) (t : Nat) :
    Loss.Detect.report 8 dense (trial x e) t ↔
      ∃n,t=visit*n+2104 ∧ (Siren.Source.current i n).tape.take 4=flag ∧ e n≠.blank := by
  have z := Loss.Detect.report_iff (fun n => visit*n)
    (fun n => arriving (position i n) (e n)=5) (fun n => decide (e n=.nick))
    (classified g h e dense) t
  have r (n : Nat) : arriving (position i n) (e n)=5 ↔ position i n=5 ∧ e n≠.blank :=
    (table _ _ (Siren.Source.invariant h n).label).2.2.2.2.2
  simpa only [r,Siren.flag_iff h] using z

theorem controls (g : Prepared x i) (u : i∈[Siren.ordinary,Siren.zero,Siren.empty])
    (e : Faults) (dense : Bool) (t : Nat) : ¬Loss.Detect.report 8 dense (trial x e) t := by
  have v : i∈Siren.Source.seeds ∧ i∈[Siren.ordinary,Siren.pause,Siren.zero,Siren.empty] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl|rfl <;> decide
  rintro p
  obtain ⟨n,_,a,_⟩ := (detected g v.1 e dense t).mp p
  exact Siren.quiet _ v.2 n ((Siren.flag_iff v.1 n).mp a)

theorem delivery (g : Prepared x Siren.start) (e : Faults) (dense : Bool) (t : Nat) :
    Loss.Detect.report 8 dense (trial x e) t ↔
      ∃n,t=visit*n+2104 ∧ 3≤n ∧ e n≠.blank := by
  have h : Siren.start∈Siren.Source.seeds := by decide
  rw [detected g h]
  simp only [Siren.flag_iff h,Siren.onset]

/-- Erase both physical ones. The receiver changes to phase six
and still prepares the next real 0110. -/
theorem retry (g : Prepared x Siren.start) (e : Faults) (dense : Bool)
    (n : Nat) (a : 3≤n) (b : e n=.blank) :
    Has (generated x e n) (-877) 4 6 ∧
    Has (trial x e (visit*n+2066)) (-877) 4 0 ∧
    sample x e n=Siren.expected 6 ∧
    (∀j,j<visit → ¬Loss.Detect.report 8 dense (trial x e) (visit*n+j)) ∧
    Has (generated x e (n+1)) (-877) 4 6 := by
  have h : Siren.start∈Siren.Source.seeds := by decide
  have p := (Siren.onset n).mpr a
  have r := (Siren.onset (n+1)).mpr (by omega)
  have v := emission g h e n
  have u := received g h e n
  have w := emission g h e (n+1)
  rw [if_pos p] at v
  rw [p,b] at u
  rw [if_pos r] at w
  refine ⟨v,u,?_,?_,w⟩
  · rw [readings g h,p,b];rfl
  intro j l d
  obtain ⟨q,t,_,z⟩ := (delivery g _ _ _).mp d
  have s : q=n := by unfold visit at *;omega
  exact z (s.symm ▸ b)

def burst (m : Nat) : Faults := fun n => if n<3+m then .blank else .pass

theorem first (g : Prepared x Siren.start) (dense : Bool) (m : Nat) :
    Loss.Detect.report 8 dense (trial x (burst m)) (visit*(3+m)+2104) ∧
      ∀s,s<visit*(3+m)+2104 → ¬Loss.Detect.report 8 dense (trial x (burst m)) s := by
  constructor
  · exact (delivery g _ _ _).mpr ⟨_,rfl,by omega,by simp [burst]⟩
  intro s l p
  obtain ⟨n,rfl,_,z⟩ := (delivery g _ _ _).mp p
  exact z (if_pos (by unfold visit at l;omega))

theorem recurring (g : Prepared x Siren.start) (e : Faults)
    (h : ∀m,∃n,m≤n ∧ e n≠.blank) (dense : Bool) :
    ∀u,∃t,u≤t ∧ Loss.Detect.report 8 dense (trial x e) t := by
  intro u
  obtain ⟨n,a,b⟩ := h (u+3)
  exact ⟨visit*n+2104,by unfold visit;omega,(delivery g _ _ _).mpr ⟨n,rfl,by omega,b⟩⟩

theorem complete :
    ∃a : Encoding, ∀i : Nibble,i∈Siren.Source.seeds →
      let x := a.row (Siren.Source.input i)
      ∀e : Faults,
        (∀n, Has (generated x e n) (-877) 4
          (if (Siren.Source.current i n).tape.take 4=flag then 6 else 0) ∧
          head (sample x e n)=(Siren.Source.current i n).tape.take 4 ∧
          (Siren.Source.current i (n+1)).tape=(Siren.Source.current i n).tape.drop 4 ++
            appendant (sample x e n) ∧
          (erased (sample x e n)=true ↔ (Siren.Source.current i n).tape.take 4=flag ∧ e n=.blank)) ∧
        (∀dense t,Loss.Detect.report 8 dense (trial x e) t ↔
          ∃n,t=visit*n+2104 ∧ (Siren.Source.current i n).tape.take 4=flag ∧ e n≠.blank) := by
  obtain ⟨a,k⟩ := encoding
  refine ⟨a,fun i h e => ⟨fun n => ?_,detected (k i h) h e⟩⟩
  obtain ⟨u,v,p,_⟩ := read (k i h) h e n
  refine ⟨?_,u,v,p⟩
  simpa only [Siren.flag_iff h] using emission (k i h) h e n

end Rule30.TagRelay.Apex.Guardian
