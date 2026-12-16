import Rule30.TrackFlagGlideSpeed

/-! Compare two consecutive local observations using the ordinary
Rule 30 update. No detector input includes a position or a velocity.
Ordinary travel is silent regardless of what lies along the route. -/
namespace Rule30.TrackFlag.Glide
open Rotor.Front.Pair.Compass
open Queue (panel)
open TrackPairRead
open TrackPairRead.Serial
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2200000

def offsets (a : Int) := [0,a,a+1,a+2,a+3]

def changed (a : Int) (old now : Row) :=
  now 0 && [0,1,2].all fun j : Int => (offsets a).any fun i => now i != step old (j+i)

def view (p : CTS.Program) (x : Row) (t : Nat) : Row := fun i => run x t (path p t+i)

def wire (a : Int) (p : CTS.Program) (x : Row) (t : Nat) :=
  if t=0 then false else changed a (view p x (t-1)) (view p x t)

def signalAt (a : Int) (p : CTS.Program) (x : Row) (u : Nat) := wire a p x (P p*u)

variable {p : CTS.Program} {x : Row} {s t d e u : Nat} {a : Int} {w : Word}

theorem predict (g : 0<t) (j : Int) :
    step (view p x (t-1)) j=run x t (path p (t-1)+j) := by
  cases t with
  | zero => omega
  | succ t =>
    simp only [Nat.add_sub_cancel,step,view,run]
    rw [show path p t+(j-1)=path p t+j-1 by omega,Int.add_assoc]

theorem test (g : 0<t) :
    wire a p x t=true ↔ run x t (path p t)=true ∧
      ∀j : Int,j∈[0,1,2] → ∃i,i∈offsets a ∧
        run x t (path p t+i)≠run x t (path p (t-1)+(j+i)) := by
  rw [wire,if_neg (by omega),changed,Bool.and_eq_true,List.all_eq_true]
  simp only [List.any_eq_true,bne_iff_ne,predict g,view,Int.add_zero]

theorem detects (h : wire a p x t=true) : ∃e d,Event p e t d := by
  by_cases g : t=0
  · simp [wire,g] at h
  have v := ((test (by omega)).mp h).2
  cases t with
  | zero => contradiction
  | succ t =>
    apply Classical.byContradiction
    intro n
    have y := smooth n
    let j := path p (t+1)-path p t
    have b : j∈[(0:Int),1,2] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      unfold j path
      omega
    obtain ⟨i,_,f⟩ := v j b
    apply f
    rw [Nat.add_sub_cancel]
    congr 1
    unfold j
    omega

theorem strobe (v : Event p e (P p*u) d) : ray p u=(panel p).source-↑d := by
  have g : epoch u=e := by
    have f := v.here
    rwa [block,Nat.mul_div_cancel_left _ (pos p)] at f
  generalize r : P p*u=s at v
  cases v with
  | reset z =>
    have k := Nat.eq_of_mul_eq_mul_left (pos p) r
    have b : label (panel p) (base (panel p) z)=z := valid (room (panel p) z).1
    simp only [Serial.ray,g,b,select,if_pos k,Int.natCast_zero,Int.sub_zero]
  | photo z i l w =>
    have k := Nat.eq_of_mul_eq_mul_left (pos p) r
    have n : u≠beginAt p z := by rw [k];exact Nat.ne_of_gt (later w.2 i l)
    simp only [Serial.ray,g,valid w.1]
    simp only [slot,Nat.add_sub_cancel_left,select,if_neg n]
    rw [if_pos ⟨w.1,w.2,by cases l <;> simp [k]⟩]
    unfold offset
    omega

theorem subset (h : signalAt a p x u=true) : signal p x u=true := by
  obtain ⟨e,d,v⟩ := detects h
  have f := ((test v.positive).mp h).1
  rw [v.dip.1] at f
  rw [signal,position,strobe v,show (panel p).P=P p by rfl,
    show (panel p).source-↑d+↑(P p*u:Nat)=(panel p).source+↑(P p*u:Nat)-↑d by omega]
  exact f

theorem pass (v : Event p e (P p*u) d) (g : signal p x u=true)
    (h : ∀j : Int,j∈[0,1,2] → ∃i,i∈offsets a ∧
      run x (P p*u) (path p (P p*u)+i)≠run x (P p*u) (path p (P p*u)+i+1+j)) :
    signalAt a p x u=true := by
  apply (test v.positive).mpr
  constructor
  · rw [signal,position,strobe v] at g
    rw [v.dip.1,show (panel p).source+↑(P p*u:Nat)-↑d=
      (panel p).source-↑d+↑(P p*u:Nat) by omega]
    exact g
  intro j l
  obtain ⟨i,r,e⟩ := h j l
  exact ⟨i,r,by rw [v.dip.2,show path p (P p*u)+1+(j+i)=path p (P p*u)+i+1+j by omega];exact e⟩

end Rule30.TrackFlag.Glide
