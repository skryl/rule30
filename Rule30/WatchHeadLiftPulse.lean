import Rule30.WatchHeadLiftTrack
import Rule30.WatchHeadLiftWave

/-!
At a firing step exactly one of the two outgoing controls changes.
No assumption is made on any cell beyond the current known packet.
-/
namespace Rule30.HeadLift
open Packet Plan.Packed Ruler
open HeadFuse (Pair)

def Select (x : Row) (j : Int) (s : Nat) (z : Bool) :=
  x (j-1)=false ∧
  (x j ^^ beat s)=z ∧
  ((x j || x (j+1)) == drive s)=z

def Tap (b : Pair) (n t : Nat) (z : Bool) :=
  Onset (input b) (cut (n+1)) (state (n+1)) t ∧
  Select (frame (input b) t) (cut (n+1)) (state (n+1)+t) z

namespace Wave

def Pulse (b : Pair) (n t i : Nat) :=
  1≤n ∧ i<4368 ∧ phase i=(state (n+1)+t)%15 ∧
  Quiet (input b) (cut (n+1)) (state (n+1)) (t+1) ∧
  Has (frame (input b) t) (cut (n+1)) (width i) (cells i)

variable {b : Pair} {n t i : Nat}

theorem data (h : i<4368) :
    (2≤width i ∧ width i≤52 ∧ phase i<15 ∧ age i≤28 ∧ left i false<70 ∧ left i true<125) ∧
    fits (phase i) (cells i)=true ∧ ∀ c : Fin 4,branch i c.val=true := by
  have e := verified ⟨i,h⟩
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at e
  exact ⟨e.1.1,e.1.2,e.2⟩

theorem Pulse.rawStep (h : Pulse b n t i) :
    ∃ c,c<4 ∧ branch i c=true ∧
      Has (frame (input b) (t+1)) (cut (n+1)) (width i) (raw i c) := by
  let f (r : Nat) := frame (input b) t (cut (n+1)+↑(width i)+↑r)
  let c := pack f 2
  have a : Has (frame (input b) t) (cut (n+1)+↑(width i)) 2 c := by
    intro k l
    simp [c,f,pack_bit,l]
  refine ⟨c,pack_lt f 2,(data h.2.1).2.2 ⟨c,pack_lt f 2⟩,?_⟩
  rw [add]
  exact Quad.Glider.after (h.2.2.2.2.append a) 1 (by omega)

theorem fitEq {x : Row} {j : Int} {s w u k : Nat}
    (h : Has x j w u) (l : 2≤w) (e : s%15=k%15) :
    fits s u=true ↔ Rail x j k := by
  rw [fits,h 0 (by omega),h 1 (by omega),Rail,beat,drive,beat,drive,e]
  simp

def Edge (i m : Nat) := ∃ c : Fin 4,link i c.val=m

theorem Pulse.linkedTick (h : Pulse b n t i) :
    (∃ m,Pulse b n (t+1) m ∧ Edge i m ∧ scope i m 0=true ∧ age i<age m ∧ ∀ z,left m z<left i z) ∨
    ∃ z m,Tap b n (t+1) z ∧ Pulse b (n+1) (t+1) m ∧ Edge i m ∧ scope i m 30=true ∧
      ∀ v,v≠z → left m v<left i v := by
  obtain ⟨c,sm,a,w⟩ := h.rawStep
  rcases h with ⟨n1,room,ph,q,_⟩
  have size := (data room).1.1
  have k : (phase i+1)%15=(state (n+1)+(t+1))%15 := by omega
  have f := fitEq w size k
  rw [branch,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at a
  rcases a with ⟨⟨bound,fall⟩,r⟩
  split at r
  · rename_i e
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at r
    obtain ⟨⟨zone,g⟩,eq⟩ := r
    left
    refine ⟨_,⟨n1,bound,g.1.trans k,?_,w.replace g.2.2 eq⟩,⟨⟨c,sm⟩,rfl⟩,zone,g.2.1,?_⟩
    · intro u l
      by_cases eq : u=t+1
      · rw [eq];exact f.mp e
      exact q u (by omega)
    intro z
    exact (fall z).resolve_right (by rw [e];simp)
  rename_i e
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at r
  rcases r with ⟨⟨⟨zone,out⟩,ph',wt⟩,eq⟩
  have nb : Has (frame (input b) (t+1)) (cut (n+2)) 30 (belt (phase i)) := by
    have b0 := intact b (n+1) (t+1) q
    rw [ph,beltMod]
    rw [show state (n+1+1)+(t+1)=state (n+1)+t+15 by unfold state;omega,beltPeriod] at b0
    exact b0
  have q' : Quiet (input b) (cut (n+2)) (state (n+2)) (t+1+1) := by
    have u := forward (installed b n) ((quietStep _ _ _).mpr q)
    exact fun v g => u v (by omega)
  have pref : Has (frame (input b) (t+1)) (cut (n+2)+↑(30:Nat)) (width i) (raw i c) := by
    rw [show cut (n+2)+↑(30:Nat)=cut (n+1) by unfold cut;omega]
    exact w
  right
  refine ⟨marked (phase i) (raw i c),_,
    ⟨⟨q,fun h => e (f.mpr h)⟩,?_⟩,
    ⟨by omega,bound,?_,q',(nb.append pref).replace wt eq⟩,⟨⟨c,sm⟩,rfl⟩,zone,?_⟩
  · rw [outcome,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at out
    have a0 := nb 29 (by decide)
    rw [show cut (n+2)+↑(29:Nat)=cut (n+1)-1 by unfold cut;omega] at a0
    refine ⟨a0.symm.trans out.1,?_,?_⟩
    · rw [marked,w 0 (by omega),Int.natCast_zero,Int.add_zero,beat,beat,k]
    rw [w 0 (by omega),w 1 (by omega),Int.natCast_zero,Int.add_zero,Int.natCast_one,
      drive,k] at out
    exact out.2.symm
  · rw [ph',ph]
    unfold state
    omega
  intro v ne
  exact (fall v).resolve_right (fun a => ne a.2.symm)

theorem Pulse.guardedTick (h : Pulse b n t i) :
    (∃ m,Pulse b n (t+1) m ∧ scope i m 0=true ∧ age i<age m ∧ ∀ z,left m z<left i z) ∨
    ∃ z m,Tap b n (t+1) z ∧ Pulse b (n+1) (t+1) m ∧ scope i m 30=true ∧
      ∀ v,v≠z → left m v<left i v := by
  rcases h.linkedTick with ⟨m,p,_,g⟩|⟨z,m,e,p,_,g⟩
  · exact Or.inl ⟨m,p,g⟩
  exact Or.inr ⟨z,m,e,p,g⟩

theorem Pulse.tick (h : Pulse b n t i) :
    (∃ m,Pulse b n (t+1) m ∧ age i<age m ∧ ∀ z,left m z<left i z) ∨
    ∃ z m,Tap b n (t+1) z ∧ Pulse b (n+1) (t+1) m ∧
      ∀ v,v≠z → left m v<left i v := by
  rcases h.guardedTick with ⟨m,p,_,g⟩|⟨z,m,e,p,_,g⟩
  · exact Or.inl ⟨m,p,g⟩
  exact Or.inr ⟨z,m,e,p,g⟩

end Wave
end Rule30.HeadLift
