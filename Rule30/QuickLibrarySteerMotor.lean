import Rule30.QuickLibrarySteer

/-!
The growing word can disturb the back of a moving register. Every
possible resulting prefix goes through a short cascade and enters
the same westward mode. The number of eastward steps before the
cascade starts is outside this finite calculation.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor
open Packet Plan.Packed

def cruise : Nat := 0x2a9c7f2a
def brake : Nat := 0x1e9c7f2a

structure Front (x : Row) (j : Int) (width value : Nat) : Prop where
  rail : ∀ i<j, x i=wall j i
  word : Has x j width value

variable {x : Row} {j : Int} {n a : Nat}

def test (n a m : Nat) (s : List Nat) :=
  Cone.anyOf (22+n) (join 1 22 0xc2ce6 a) 11 (12+m) (s.map (join 1 12 0x30b))

theorem Front.goes {m : Nat} {s : List Nat} (h : Front x j n a) (ok : test n a m s=true) :
    ∃ b∈s, Front (run x 11) (j+1) m b := by
  have left : Has x (j-22) 22 0xc2ce6 := by
    intro i hi
    rw [h.rail _ (by omega),wall,show j-22+↑i-j=↑i-22 by omega]
    exact (show ∀ k : Fin 22, (0xc2ce6:Nat).testBit k.val=base (↑k.val-22)
      by decide +kernel) ⟨i,hi⟩
  have raw := h.word
  rw [show j=j-22+↑(22:Nat) by omega] at raw
  obtain ⟨w,mem,both⟩ := Cone.choices (left.append raw) ok
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
  obtain ⟨lo,hi⟩ := both.split
  rw [show j-22+↑(11:Nat)+↑(12:Nat)=j+1 by omega] at hi
  refine ⟨b,hb,?_,hi⟩
  intro i l
  by_cases far : i<j-11
  · have e : run x 11 i=run (wall j) 11 i :=
      light_cone (fun k _ _ => h.rail k (by omega))
    rw [e,run_wall,wall,wall,base,base]
    congr 2
    omega
  let k := (i-(j-11)).toNat
  have eq : j-22+↑(11:Nat)+↑k=i := by unfold k;omega
  have v := lo k (by omega)
  have table : ∀ q : Fin 12, (0x30b:Nat).testBit q.val=base (↑q.val-12) := by decide +kernel
  rw [eq,table ⟨k,by omega⟩] at v
  rw [←v,wall,show i-(j+1)=↑k-12 by omega]

private structure Stage where
  bits : Nat
  words : List Nat

private def stage : Nat → Stage
  | 0 => ⟨30,[brake]⟩
  | 1 => ⟨30,[0x3dc7f2a,0x5dc7f2a,0x79c7f2a,0x15dc7f2a,0x179c7f2a,0x229c7f2a,
    0x23dc7f2a,0x25dc7f2a,0x279c7f2a,0x2f9c7f2a,0x33dc7f2a,0x379c7f2a,0x3f9c7f2a]⟩
  | 2 => ⟨26,[0x347f2a,0x887f2a,0x1087f2a,0x1347f2a,0x1c87f2a,0x1dc7f2a,0x2347f2a,
    0x2b47f2a,0x3087f2a,0x3347f2a,0x3487f2a,0x3b47f2a]⟩
  | 3 => ⟨21,[0x4df2a,0x6df2a,0xadf2a,0xedf2a,0x147f2a,0x14df2a,0x16df2a,0x1edf2a]⟩
  | 4 => ⟨15,[0x6aa,0x16aa,0x26aa,0x46aa,0x5f2a]⟩
  | 5 => ⟨11,[0x6aa,0x78a]⟩
  | _ => ⟨10,[0x14,0x194,0x214,0x314,0x38a]⟩

private def works (p q : Stage) := p.words.all (fun v => test p.bits v q.bits q.words)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem verified : ∀ k : Fin 6, works (stage k.val) (stage (k.val+1))=true := by
  decide +kernel

private theorem travel (h : Front x j 30 brake) (k : Nat) (le : k≤6) :
    ∃ b∈(stage k).words, Front (run x (11*k)) (j+↑k) (stage k).bits b := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,run,Int.natCast_zero,Int.add_zero]
    exact ⟨brake,List.mem_cons_self,h⟩
  | succ k ih =>
    obtain ⟨a,ha,f⟩ := ih (by omega)
    have v := verified ⟨k,by omega⟩
    have ok := List.all_eq_true.mp v a ha
    rw [Nat.mul_succ,run_add,Int.natCast_succ,←Int.add_assoc]
    exact f.goes ok

/-- One of two observable times suffices for entry into the ordinary
westward mode, independently of all cells to the right of the brake. -/
theorem reverse (h : Front x j 30 brake) :
    Present (run x 131) (j-13) false ∨ Present (run x 142) (j-12) false := by
  obtain ⟨b,hb,w⟩ := travel h 6 (by decide)
  change Front (run x 66) (j+6) 10 b at w
  by_cases early : agree 4 b 4=true
  · left
    rw [show (131:Nat)=66+65 by decide,run_add,show j-13=j+6-19 by omega]
    exact west_entry w.rail (w.word.replace (by decide) early)
  right
  have late : b=0x38a := by
    simp only [stage,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl <;> first | rfl | exact False.elim (early (by decide))
  subst b
  obtain ⟨a,ha,k⟩ := w.goes (s:=[4]) (m:=4) (by decide +kernel)
  rw [List.mem_singleton] at ha
  subst a
  rw [show (142:Nat)=66+(11+65) by decide,run_add,run_add,show j-12=j+6+1-19 by omega]
  exact west_entry k.rail k.word

end Rule30.Quick.Seven.Library.Steer.Motor
