import Rule30.MovingReelMarchExterior

/-!
A bounded local decoder identifies the actual instruction at
every handoff. It also distinguishes the end of a finite
program. The decoder is never used to advance the orbit.
-/
namespace Rule30.MovingReel.March.Logic
open Center.Reverse (word)

def decoder (z : Row) : Option Op :=
  let h := word z (-13) 13
  if h=0x87 then some (if run z 16 (-14) then .invert else .copy)
  else if h=0x86 then some .clear else if h=0x8f then some .set else none

variable {p : Program} {k : Nat} {z : Row} {r : Form} {b c : Bool}

theorem Ready.op (a : Ready z p r) : decoder z=p 0 := by
  by_cases e : p 0=none
  · have h : word z (-13) 13=0x20f := by
      rw [Center.words_equal (y:=stop) (b:= -13) (fun i _=>by
        rw [a.west _ (by omega),field,if_pos e])]
      decide +kernel
    rw [decoder,h,e];rfl
  have d := a.command e (t:=16) (by decide)
  have g := header a.west e
  rw [decoder,d,g,ctrl]
  cases q : p 0 with
  | none => contradiction
  | some c => cases c <;> decide +kernel

theorem fetch (h : defined p k) (b : Bool) :
    decoder (station (boot p b) k)=p k := (execute h b).op

theorem portion (w : List Op) (l : k≤w.length) : defined (finite w) k :=
  fun i f=>enough w i (by omega)

theorem exactProgram {w v : List Op}
    (e : boot (finite w) b=boot (finite v) c) : w=v ∧ b=c := by
  have g : b=c := by
    have h := congrFun e 3
    simpa [boot,seed] using h
  have q (i : Nat) (l : i≤w.length) (d : i≤v.length) : w[i]?=v[i]? := by
    change finite w i=finite v i
    rw [←fetch (portion w l) b,←fetch (portion v d) c,e]
  have l : w.length=v.length := by
    by_cases a : w.length<v.length
    · have h := q _ (Nat.le_refl _) (Nat.le_of_lt a)
      rw [List.getElem?_eq_none (Nat.le_refl _),List.getElem?_eq_getElem a] at h
      contradiction
    by_cases a : v.length<w.length
    · have h := q _ (Nat.le_of_lt a) (Nat.le_refl _)
      rw [List.getElem?_eq_none (Nat.le_refl _),List.getElem?_eq_getElem a] at h
      contradiction
    omega
  refine ⟨?_,g⟩
  apply List.ext_getElem?
  intro i
  by_cases d : i≤w.length
  · exact q i d (by omega)
  rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

theorem Ready.raise (a : Ready z p r) (e : r.bit=false) : Ready (put z) p .raised := by
  have h : word z 0 7=82 := by
    cases r <;> first | exact a.token | contradiction
  refine ⟨fun j l=>by rw [put,if_neg (by omega),a.west _ l],?_⟩
  have u : word (put z) 0 7=word (seed true) 0 7 := by
    apply Center.words_equal
    intro j l
    rw [Int.zero_add,put,seed,if_neg (by omega : ¬(j:Int)<0)]
    split
    · rfl
    have d := Center.word_bit z 0 l
    rw [Int.zero_add,h] at d
    simpa using d.symm
  rw [u];decide +kernel

theorem intervention (h : defined p (k+1)) (e : evaluate p b k=false) :
    let u := station (boot p b) k
    run (put u) 26 (-10)=((p k).getD .copy).eval true ∧
    run u 26 (-10)=((p k).getD .copy).eval false ∧ decoder (put u)=decoder u := by
  have d := execute (p:=p) (k:=k) (fun i l=>h i (by omega)) b
  have f : Active (skip p k) := h _ (by omega)
  have g := d.raise ((form_bit ..).trans e)
  have l := (d.next f).pin
  have r := (g.next f).pin
  rw [(Form.canonical _).1,form_bit,e] at l
  rw [(Form.canonical _).1] at r
  exact ⟨r,l,g.op.trans d.op.symm⟩

end Rule30.MovingReel.March.Logic
