import Rule30.WatchHeadCompareApproach

/-!
The right packet is one bit and twelve zeros. Its leading thirteen
sites at times 9+4m are independent of every site farther right.
The two packets collide exactly on their leading ones.
-/
namespace Rule30.HeadCompare

open Packet (Has evolve agree)
open Plan.Packed (join)

private def wave (r e : Bool) : Nat := if r then 4987 else if e then 1782 else 0

private theorem lead (r e : Bool) :
    agree 13 (evolve (join 1 18 0 (mark r e)) 9) (wave r e)=true ∧
    agree 13 (evolve (join 1 8 0 (wave r e)) 4) (wave r e)=true := by
  cases r <;> cases e <;> decide +kernel

variable {v : Row} {j : Int} {a : Nat} {x y z r e : Bool}

private theorem incoming (m : Nat)
    (clear : ∀ i, j≤i → i<j+2*↑(9+4*m:Nat) → v i=false)
    (flag : Has v (j+2*↑(9+4*m:Nat)) 13 (mark r e)) :
    Has (run v (9+4*m)) (j+↑(9+4*m:Nat)) 13 (wave r e) := by
  induction m generalizing j with
  | zero =>
    have p : Has v j 18 0 := by
      intro i hi
      rw [clear _ (by omega) (by omega)]
      simp
    rw [show j+2*↑(9+4*0:Nat)=j+↑(18:Nat) by omega] at flag
    exact ((p.append flag).after 9 (m:=13) (by decide)).replace (Nat.le_refl _) (lead r e).1
  | succ m ih =>
    let t := 9+4*m
    have f : 9+4*(m+1)=t+4 := by unfold t;omega
    have p : Has (run v t) (j+↑t) 8 0 := by
      intro i hi
      rw [blank _ _ _ (fun k l u => clear k (by omega) (by omega))]
      simp
    rw [show j+2*↑(9+4*(m+1):Nat)=j+8+2*↑t by omega] at flag
    have q := ih (j:=j+8) (fun i l u => clear i (by omega) (by omega)) flag
    rw [show j+8+↑(9+4*m:Nat)=j+↑t+↑(8:Nat) by unfold t;omega] at q
    rw [f,run_add,show j+↑(t+4:Nat)=j+↑t+↑(4:Nat) by omega]
    exact ((p.append q).after 4 (m:=13) (by decide)).replace (Nat.le_refl _) (lead r e).2

theorem Path.distant (h : Path v j a x y z r e) :
    Has (run v (ticks a)) (j+↑(ticks a)+↑(17:Nat)) 13 (high r e) := by
  let w : Row := fun i => if i=j+17 then false else v i
  let m := 243+512*a
  have f : ticks a=9+4*m := by unfold ticks m;omega
  have p := length a
  have c : ∀ i, j+17≤i → i<j+17+2*↑(9+4*m:Nat) → w i=false := by
    intro i l u
    by_cases e : i=j+17
    · simp [w,e]
    rw [show w i=v i by simp [w,e]]
    exact h.clear i (by omega) (by omega)
  have g : Has w (j+17+2*↑(9+4*m:Nat)) 13 (mark r e) := by
    intro i hi
    rw [←f,h.flag _ hi]
    simp [w,show j+17+2*↑(ticks a)+↑i≠j+17 by omega]
  have b := incoming m c g
  rw [←f] at b
  intro i hi
  by_cases zero : i=0
  · rw [zero,show j+↑(ticks a)+↑(17:Nat)+↑(0:Nat)=j+17+↑(ticks a) by omega,
      h.first.2.2.2.2]
    cases r <;> cases e <;> decide
  have eq : ∀ r e : Bool, ∀ i : Fin 13, i.val≠0 →
      (high r e).testBit i.val=(wave r e).testBit i.val := by decide +kernel
  rw [show (high r e).testBit i=(wave r e).testBit i from eq r e ⟨i,hi⟩ zero,
    b i hi,show j+↑(ticks a)+↑(17:Nat)=j+17+↑(ticks a) by omega]
  apply light_cone
  intro k l _
  simp [w,show k≠j+17 by omega]

def Offered (v : Row) (j : Int) (x y z r e : Bool) := Has v j 30 (offer x y z r e)

theorem Path.arrival (h : Path v j a x y z r e) :
    Offered (run v (ticks a)) (j+↑(ticks a)) x y z r e :=
  Has.append h.nearby h.distant

end Rule30.HeadCompare
