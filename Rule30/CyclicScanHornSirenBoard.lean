import Rule30.CyclicScanHornSirenCut

/-! At fixed p both inputs have the same ultimately periodic western instructions and one common pair of exteriors. After the finite prefix, the physical control sequence repeats every 56 Nine turns. -/
namespace Rule30.CyclicScan.HornSiren
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
open Rotor.Front.Pair.Compass.Siren (flag Burst)
open Key
set_option Elab.async false

def endAt (p : Nat) := 4*(date p+5)

theorem repeatsKey (p k : Nat) (l : endAt p≤k) :
    key p (k+8)=key p k := by
  have t : date p+5≤k/4 := by unfold endAt at l;omega
  have q : primary p (k/4+2)=primary p (k/4) := by
    unfold primary
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    let u := k/4-date p-5
    rw [show k/4+2-date p=u+2+5 by unfold u;omega,
        show k/4-date p=u+5 by unfold u;omega,post,post,Nat.add_mod_right]
  have d : doubledAt p (k/4+2)=doubledAt p (k/4) := by
    unfold doubledAt
    rw [decide_eq_true (by omega),decide_eq_true (by omega)]
  unfold key task
  rw [show (k+8)/4=k/4+2 by omega,show (k+8)%4=k%4 by omega,q,d]

theorem repeats (p : Nat) : Repeats (script (key p)) (7*endAt p) 56 := by
  refine ⟨by decide,fun i l => ?_⟩
  rw [script,script,show (i+56)/7=i/7+8 by omega,show (i+56)%7=i%7 by omega,
    show i/7+8+1=i/7+1+8 by omega,repeatsKey _ _ (by omega),repeatsKey _ _ (by omega)]

def select (e : Encoding) (p : Nat) : Encoding where
  left := e.left
  right := e.right
  start w := e.start (List.replicate (begins (key p) (w.head?.getD false)).val false)
  data w := e.data (List.replicate (begins (key p) (w.head?.getD false)).val false)

theorem common (p : Nat) : ∃e : Encoding,∀b,Ready (e.row (input p b)) (key p) b := by
  obtain ⟨a,d,l,_,h⟩ := recurring (repeats p)
  refine ⟨select (install (script (key p)) a d l) p,fun b => ?_⟩
  have g := h (List.replicate (begins (key p) b).val false)
  rw [reads] at g
  exact g

theorem physical (p : Nat) : ∃e : Encoding,∀b,
    let x := e.row (input p b)
    Ready x (key p) b ∧ simulation.Rel (initialState p b) x ∧
    (Halts CTS.next original.marked (initialState p b) ↔ detector.eventually x) ∧
    (∀t,detector.fires (run x t) ↔
      ∃k,t=dateAt k ∧ Burst (payload (run x (writeTime k)))) ∧
    (b=true → ∀m, Reissued x (date p+(m+5))) := by
  obtain ⟨e,h⟩ := common p
  refine ⟨e,fun b => ⟨h b,starts (h b),(h b).correct,(h b).adjacent,?_⟩⟩
  rintro rfl m
  exact ((h true).generations m).1

end Rule30.CyclicScan.HornSiren
