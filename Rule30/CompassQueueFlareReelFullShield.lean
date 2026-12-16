import Rule30.CompassQueueFlareReelFullLayout

/-! A high in the selected western subword is equivalent to nonexhaustion. All data to the east are free. The westernmost high makes the shield. If all western slots are low the pulse source has a clear path. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

def west (v : Word) : Word :=
  List.ofFn fun i : Fin v.length => eligible v.length i.val && v[i.val]

variable {v : Word} {n i j t : Nat} {x : Int}

theorem west_length (v : Word) : (west v).length=v.length := by simp [west]

theorem membership (v : Word) : true ∈ west v ↔ running v := by
  rw [west,List.mem_ofFn,running,record,labels_iff]
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,odd,advance,Bool.false_xor,
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨i,⟨a,b⟩,l⟩
    exact ⟨by omega,⟨i,l,b⟩⟩
  rintro ⟨a,i,l,b⟩
  exact ⟨i,⟨by omega,b⟩,l⟩

theorem prefix_data (h : x<edge v.length+26) :
    selected v x=Reel.selected (west v) 0 x := by
  rw [Bool.eq_iff_iff,selection,Reel.selection]
  constructor
  · rintro ⟨i,q,rfl⟩
    have e : eligible v.length i.val=true := by
      rcases side i.isLt with a|a
      · exact a.1
      omega
    have b : label i.val=true := (Bool.and_eq_true _ _).mp e |>.2
    rw [flip,if_pos b] at q
    refine ⟨⟨i.val,by rw [west_length];exact i.isLt⟩,?_,?_⟩
    · simp [west,e,q]
    simp [spot,west_length,port,lane,e,b,shift]
  rintro ⟨i,q,g⟩
  have l : i.val<v.length := by have := west_length v;omega
  simp only [west,List.getElem_ofFn,Bool.and_eq_true] at q
  have b : label i.val=true := (Bool.and_eq_true _ _).mp q.1 |>.2
  refine ⟨⟨i.val,l⟩,?_,?_⟩
  · simpa [flip,b] using q.2
  simp only [spot,west_length,Int.natCast_zero,Int.add_zero] at g
  simp [port,lane,q.1,g,b,shift]

theorem west_agrees (l : x<edge v.length) : layout v x=begin (west v) 0 x := by
  rw [installed,west_length,layout,reservoir,prefix_data (by omega),if_neg (by omega : x≠edge v.length),
    if_neg (by omega : x≠edge v.length)]
  split
  · rename_i a
    obtain ⟨i,_,rfl⟩ := (Reel.selection ..).mp a
    rw [bare,same (j:=166) (by unfold spot slot;omega)];decide
  rfl

theorem locked (e : Earliest (west v) i) :
    Cut.Locked (slide (layout v) (wall (west v).length i 0)) 0 := by
  have a := protect e (Nat.zero_le _)
  have g := margin e.1.choose
  rw [west_length] at g
  have p (y : Int) (l : y<15) :
      slide (layout v) (wall (west v).length i 0) y =
      slide (begin (west v) 0) (wall (west v).length i 0) y := by
    rw [slide,slide,west_agrees (by unfold wall spot loadTime;rw [west_length];omega)]
  refine ⟨fun y l => (p y (by omega)).trans (a.1 y l),?_⟩
  have f : word (slide (layout v) (wall (west v).length i 0)) 6 9=
      word (slide (begin (west v) 0) (wall (west v).length i 0)) 6 9 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases y : j<9
    · rw [word_bit _ _ y,word_bit _ _ y,p _ (by omega)]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _)
      (Nat.pow_le_pow_right (by decide) (by omega : 9≤j))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _)
        (Nat.pow_le_pow_right (by decide) (by omega : 9≤j)))]
  rw [f]
  exact a.2

theorem protected_region (h : running v) (t : Nat) (l : x≤117) :
    run (layout v) t x=bit (38+x+39*↑t) := by
  obtain ⟨i,e⟩ := first ((membership v).mpr h)
  have a := (locked e).keep (by decide) t
  have z := a.1 (x-wall (west v).length i 0) (by unfold wall spot slot;omega)
  rw [slideRun,slide,Int.sub_add_cancel] at z
  rw [z]
  exact same (by unfold wall spot slot loadTime;omega)

theorem quiet (h : running v) : Quiet (trace (layout v) 2) := fun t => protected_region h t (by decide)

theorem open_field (h : ¬running v) : Mill.Socket.Open (reservoir v) (width v.length) := by
  intro x l
  have g : x<edge v.length+26 := by unfold edge;unfold Mill.base at l;omega
  rw [reservoir,prefix_data g,if_neg]
  · exact (Mill.Socket.ready _).opened x l
  rw [Reel.selection]
  rintro ⟨i,p,_⟩
  exact h ((membership v).mp (List.mem_iff_getElem.mpr ⟨i.val,i.isLt,p⟩))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full
