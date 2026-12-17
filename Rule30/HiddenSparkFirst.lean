import Rule30.HiddenSparkWindow

/-!
Only the first arrival is timed. Later events are irrelevant to
the test, which accepts the first occurrence of the seven-bit word.
-/
namespace Rule30.HiddenSpark
open HiddenTile HiddenTile.Relay
open Ruler (frame)
open HiddenBeacon (Word)

variable {m t n : Nat} {w : Data}

theorem distant (l : t<119) :
    ¬Word (run (seed w true true) t) (2-10*↑m) := by
  intro e
  apply HiddenBeacon.quiet (labels w) t (2-10*↑m-↑t)
  intro i r
  have v := plain w true true t (2-10*↑m-↑t+↑i) (by omega)
  rw [frame,show (2:Int)-10*↑m-↑t+↑i+↑t=2-10*↑m+↑i by omega] at v
  exact v.symm.trans (e i r)

theorem crossing (r : t<68) (l : date n+t<report m) :
    ¬Word (run (seed w true true) (date n+t)) (2-10*↑m) := by
  obtain ⟨c,u⟩ := (travel w n).strip t (Nat.le_of_lt r)
  rw [←Ruler.add] at c u
  let j := -78*(n:Int)-78
  let k := (2:Int)-10*↑m-↑(date n+t:Nat)-j
  intro e
  have g : Word (frame (seed w true true) (date n+t)) (j+k) := by
    intro i z
    rw [frame,show j+k+↑i+↑(date n+t:Nat)=2-10*↑m+↑i by unfold k;omega]
    exact e i z
  by_cases h : n<m+4
  · apply HiddenBeacon.quiet (tags (tail (fun i => w (i+n)))) t k
    intro i z
    have y := g i z
    rwa [c _ (by unfold j k date at *;omega),show j+k+↑i-j=k+↑i by omega] at y
  unfold report date at l
  let d : Fin 8 := ⟨n-(m+4),by omega⟩
  have q : k=offset d.val t := by unfold offset k j d date;dsimp only;omega
  rw [q] at g
  exact excludes c u r d (by unfold d;dsimp only;omega) g

theorem before (l : t<report m) :
    ¬hit (run (input m w true true) t) := by
  intro e
  have g : Word (run (seed w true true) t) (2-10*↑m) := by
    intro i hi
    have z := e i hi
    rwa [input,moved,show (2:Int)+↑i-10*↑m=2-10*↑m+↑i by omega] at z
  by_cases h : t<119
  · exact distant h g
  have eq : t=date ((t-119)/68)+(t-119)%68 := by unfold date;omega
  exact crossing (Nat.mod_lt _ (by decide : 0<68)) (eq ▸ l) (eq ▸ g)

theorem first (m : Nat) (w : Data) :
    hit (run (input m w true true) (917+68*m)) ∧
      ∀ t<917+68*m, ¬hit (run (input m w true true) t) := by
  rw [show 917+68*m=report m by unfold report date;omega]
  exact ⟨alarm m w,fun _ l => before l⟩

end Rule30.HiddenSpark
