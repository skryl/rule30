import Rule30.ForwardLoomBend

/-! A compact terminal interface. The 24 low cells are the seven-cell
join and part of the 85-site medium. Only one of the two phases
requires the extra eastern high. -/
namespace Rule30.ForwardLoom.Bend
open HiddenTile Ruler

def payload (a : Bool) := if a then 0x35e48cb else 0xc5e48cb
def Port (x : Row) (a : Bool) := Strip x (-24) 28 (payload a) ∧ (a=true → x 4=true)

theorem Port.bit {x : Row} {a : Bool} (h : Port x a) : x 0=a := by
  have e := h.1 24 (by decide)
  cases a <;> exact e

variable (n : Nat) (a : Bool)

theorem contact : Strip (run (seed n a) (date n)) 0 4 (Phase.header a) := by
  intro i hi
  have v := Phase.contact (Phase.loaded (sender n) a) n i hi
  rw [← east _ _ _ _ (by change inlet n≤inlet n+↑i;omega),frame] at v
  rwa [show Phase.lip (sender n) n+↑i+↑(Phase.transit n+9)=0+↑i by
    change inlet n+↑i+↑(date n)=0+↑i
    have := here n; omega] at v

theorem extra : run (seed n true) (date n) 4=true := by
  rw [show (4:Int)=inlet n+4+↑(date n) by have := here n;omega]
  change frame _ _ _=true
  rw [east _ _ _ _ (by omega)]
  have h := Phase.arrive (Phase.loaded (sender n) true) n
  obtain ⟨i,hi,g⟩ := (h.strip 26 (by decide)).2
  have z : ∀ j : Fin (stage 26).count, 56<(stage 26).width j.val ∧
      ((stage 26).value j.val).testBit 56=true := by decide +kernel
  have e := (g 56 (z ⟨i,hi⟩).1).trans (z ⟨i,hi⟩).2
  rw [← Ruler.add,show delay true+68*Phase.rounds true n+26=date n by
    rw [date,(Phase.plan true n (sender n)).1];rfl,
    show Phase.lip (sender n) n+Phase.offset true-78+↑(56:Nat)=inlet n+4 by
      unfold inlet Phase.offset;simp;omega] at e
  exact e

theorem pad (i : Int) (l : i<0) :
    run (seed n a) (date n) i=ground 9 i := by
  have e := preserved n a (show date n≤date n by omega) (inlet n+i) (by omega)
  rw [frame,show inlet n+i+↑(date n)=i by have := here n;omega,
    show inlet n+i-inlet n=i by omega] at e
  rw [e]
  simp only [ground,west,if_pos l,show date n%17=9%17 by unfold date Phase.transit;omega]

theorem dock : Port (run (seed n a) (date n)) a := by
  refine ⟨?_,?_⟩
  · intro i hi
    by_cases l : i<24
    · have z : ∀ b,∀ j : Fin 24,
          ground 9 (-24+↑j.val)=(payload b).testBit j.val := by decide +kernel
      rw [pad _ _ _ (by omega)]
      exact z a ⟨i,l⟩
    have z : ∀ b,∀ j : Fin 4,
        (Phase.header b).testBit j.val=(payload b).testBit (j.val+24) := by decide +kernel
    have e := (contact n a (i-24) (by omega)).trans (z a ⟨i-24,by omega⟩)
    dsimp only at e
    rwa [show 0+↑(i-24:Nat)=(-24:Int)+↑i by omega,show i-24+24=i by omega] at e
  intro h
  subst a
  exact extra n

end Rule30.ForwardLoom.Bend
