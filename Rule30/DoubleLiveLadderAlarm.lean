import Rule30.DoubleLiveLadderInput

/-!
The quiet tail preserves every control decision of the finite
transfers and introduces no further alarms. At the late clock
falls the neighboring pair has reset after nine high ticks.
-/
namespace Rule30.Two.Ladder
open Double.Live (Train west level Fits detector detector_probe)
open Quick.Decade (clock)
open LiveCycle (delay)

def baseline (i j : Nat) := Double.Live.seed (Transfer.first i j) (Transfer.second i j) 0

theorem original (i j : Nat) : Fits (baseline i j) (Transfer.first i j) (Transfer.second i j) :=
  Double.Live.fits_seed _ _ _

private theorem same_west (a b : Train) (u t : Nat)
    (h : ∀ k≤t+u, a k=b k) : west a u t=west b u t := by
  induction u using Nat.strongRecOn generalizing t with
  | ind u ih =>
    match u with
    | 0 => exact h _ (by omega)
    | 1 => rw [west,west,h _ (by omega),h _ (by omega)]
    | i+2 => rw [west,west,ih _ (by omega) _ (fun _ v => h _ (by omega)),
        ih _ (by omega) _ (fun _ v => h _ (by omega)),
        ih _ (by omega) _ (fun _ v => h _ (by omega))]

theorem retained (i j t : Nat) (u : Int) (a : ↑t-u<↑(endTime i j)) :
    run (install i j) t u=run (baseline i j) t u := by
  rw [encoded]
  apply light_cone
  intro v l _
  rw [baseline,Double.Live.seed,seed]
  by_cases e : v≤0
  · rw [if_pos e,if_pos e]
    apply same_west
    intro k b
    rw [line,if_pos (by omega)]
  rw [if_neg e,if_neg e,Nat.zero_testBit]

private theorem low (n : Nat) : clock n=false ↔ n%10=9 := by
  have h : ∀ k : Fin 10, (511:Nat).testBit k.val=false ↔ k.val=9 := by decide
  exact h ⟨n%10,by omega⟩

private theorem quiet (i j t : Nat) (l : endTime i j≤t)
    (z : line i j t=false) :
    ∃ s, t=s+9 ∧ ∀ k<9, line i j (s+k)=true := by
  rw [line,if_neg (by omega),low] at z
  refine ⟨t-9,by omega,?_⟩
  intro k a
  rw [line,if_neg (by omega)]
  exact (show ∀ b : Bool, b≠false → b=true by decide) _ (by rw [ne_eq,low];omega)

theorem all_west (i j t u : Nat) :
    run (install i j) t (-↑u)=west (line i j) u t := by
  induction t using Nat.strongRecOn generalizing u with
  | ind t ih =>
    cases t with
    | zero => rw [encoded,run,seed_left]
    | succ t =>
      cases u with
      | zero =>
        by_cases l : t+1<endTime i j
        · rw [retained _ _ _ _ (by omega),west,line,if_pos l]
          exact (original i j).emit _
        have z : run (install i j) t 0=line i j t := ih _ (by omega) 0
        have u : run (install i j) t (-1)=west (line i j) 1 t := ih _ (by omega) 1
        have b : (run (install i j) t 0 || run (install i j) t 1)=line i j t := by
          rw [z]
          cases e : line i j t
          · by_cases p : t<endTime i j
            · rw [line,if_pos p,Double.Live.level_high _ _ (by unfold endTime at *;omega)
                (by unfold endTime at *;omega)] at e
              contradiction
            obtain ⟨s,v,g⟩ := quiet i j t (by omega) e
            have q := Center.reset (x:=install i j) (i:=0) s (fun k a =>
              (show run (install i j) (s+k) 0=line i j (s+k) from ih _ (by omega) 0).trans
                (g k a))
            simp only [Int.zero_add] at q
            rw [v,q.1];rfl
          rfl
        change (run (install i j) t (-1) ^^
          (run (install i j) t 0 || run (install i j) t 1))=line i j (t+1)
        rw [u,west,b,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
      | succ u =>
        rw [run,Rule30.step,localRule,show -↑(u+1:Nat)-1= -↑(u+2:Nat) by omega,
          show -↑(u+1:Nat)+1= -↑u by omega,ih _ (by omega),ih _ (by omega),ih _ (by omega),
          west,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem emit (i j t : Nat) : run (install i j) t 0=line i j t := all_west i j t 0

private theorem short (i j t : Nat) (h : endTime i j≤t+64)
    (l : t<endTime i j) : line i j t=true := by
  rw [line,if_pos l]
  let v := Transfer.build i j
  have b : 64*v.bound≤t := by unfold endTime at h;unfold v Transfer.build;dsimp;omega
  exact v.stopB.quiet v.stopC t b

theorem sheared {x y : Row} (h : ∀ k : Int, -64≤k → k≤2 → x k=y k) :
    (detector false).fires x ↔ (detector false).fires y := by
  have e (i : Fin (detector false).pattern.length) :
      x ((detector false).start+↑i.val)=y ((detector false).start+↑i.val) := by
    have l : i.val<67 := by simpa only [detector,List.length_ofFn] using i.isLt
    apply h <;> change _ ≤ _ <;> simp [detector] <;> omega
  simp only [Detector.fires,e]

theorem fires (i j t : Nat) :
    (detector false).fires (run (install i j) t) ↔ t=delay i j ∧ (i+j)%2=0 := by
  by_cases a : t+64<endTime i j
  · rw [sheared (y:=run (baseline i j) t) (fun k l _ => retained _ _ _ _ (by omega)),
      (original i j).event,← (Transfer.initial i j).event,Transfer.alarm_at]
    rfl
  have e : t≠delay i j := by unfold delay Transfer.last;unfold endTime at a;omega
  refine iff_of_false ?_ (fun b => e b.1)
  intro hit
  obtain ⟨u,v,_⟩ := detector_probe hit
  rw [emit] at u
  by_cases l : t<endTime i j
  · rw [short i j t (by omega) l] at u
    contradiction
  obtain ⟨s,m,g⟩ := quiet i j t (by omega) u
  have b := Center.reset (x:=install i j) (i:=0) s (fun k q => (emit i j _).trans (g k q))
  simp only [Int.zero_add] at b
  rw [m,b.2] at v
  contradiction

end Rule30.Two.Ladder
