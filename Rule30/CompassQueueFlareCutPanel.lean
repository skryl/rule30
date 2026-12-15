import Rule30.CompassQueueFlareCutLock

/-! Four consecutive sites ending at the pin give a continuously
watched alarm. A mark veto is permanent even for this earlier word. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cut
open Bell.Crest.Scan.Relay (Contact)
open Packet (Has evolve)
open Center.Reverse (word short)

def panel : Detector := ⟨7,[true,true,false,false],by decide⟩

theorem fires (x : Row) :
    panel.fires x ↔ x 7=true ∧ x 8=true ∧ x 9=false ∧ x 10=false := by
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩,h ⟨3,by decide⟩⟩
  rintro ⟨a,b,c,d⟩ ⟨i,l⟩
  change i<4 at l
  match i with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact c
  | 3 => exact d
  | _+4 => omega

theorem packed (x : Row) : panel.fires x ↔ word x 7 4=3 := by
  rw [fires,word,word,word,word,word]
  change _ ↔ (x 7).toNat+2*((x 8).toNat+2*((x 9).toNat+2*((x 10).toNat+2*0)))=3
  cases x 7 <;> cases x 8 <;> cases x 9 <;> cases x 10 <;> decide

variable {x : Row} {q : Bool} {r : Nat}

theorem panelContact (h : Contact x q) :
    run x 1 10=false ∧ run x 2 7=true ∧ run x 2 8=true ∧ run x 2 9=false ∧ run x 2 10=q := by
  have g := baseRun (openWest h) 1
  have v := baseRun (openWest h) 2
  rw [g 10 (by decide),v 7 (by decide),v 8 (by decide),v 9 (by decide)]
  exact ⟨by decide,by decide,by decide,by decide,(read h false).trans (Bool.xor_false _)⟩

theorem toggled (h : Contact x q) : panel.fires (cut x false) ↔ q=true := by
  obtain ⟨_,a,b,c,d⟩ := panelContact h
  rw [fires,cut,show lag false=2 by decide,show pin false=10 by decide,
    Copy.flip,Copy.flip,Copy.flip,Copy.flip,if_neg (by decide),
    if_neg (by decide),if_neg (by decide),if_pos rfl,a,b,c,d]
  cases q <;> decide

private theorem avoid : ∀ j : Fin 11,∀ i : Fin 16,∀ b : Fin 2,
      (shield j.val).testBit (32*i.val+6+b.val)=false := by decide +kernel

theorem protectedPanel (h : Locked x r) (l : r<11) : ¬panel.fires x := by
  have p : Has x 6 9 (word x 6 9) := fun i v => Center.word_bit x 6 v
  rw [packed,chip p (r:=1) (by decide) (by decide)]
  have z : word x 6 9<512 := short ..
  intro g
  rw [Nat.shiftRight_eq_div_pow] at g
  have e := avoid ⟨r,l⟩ ⟨word x 6 9/32,by omega⟩ ⟨word x 6 9%2,by omega⟩
  dsimp only at e
  rw [show 32*(word x 6 9/32)+6+word x 6 9%2=word x 6 9 by omega] at e
  exact Bool.false_ne_true (e.symm.trans h.2)

private theorem kept : ∀ t : Fin 7,
    ((evolve (switched false 320) t.val >>> (25-t.val))%16)≠3 := by decide +kernel

theorem veto (h : PulseAt x 9 false) : ¬panel.eventually (cut x false) := by
  rintro ⟨t,y⟩
  by_cases l : t<7
  · have g := flipBit h.1 false 10
    rw [h.2,show profile false=320 by decide,show lag false=2 by decide] at g
    have w := g.after t (m:=35-2*t) (by omega)
    rw [packed,chip w (r:=25-t) (by omega) (by omega)] at y
    exact kept ⟨t,l⟩ y
  have a := (lock h).keep (by decide) (t-7)
  rw [←run_add,show delay false+(t-7)=t by rw [show delay false=7 by decide];omega] at a
  exact protectedPanel a (by omega) y

theorem standbyDark (h : Armed x 9) (t : Nat) (l : t<11) :
    ¬panel.fires (run x t) := by
  have f : ∀ t : Fin 11,∀ z : Fin 16,(standby t.val).testBit z.val=true →
      ¬(bit (45+39*↑t.val)=true ∧ bit (46+39*↑t.val)=true ∧
      z.val.testBit 0=false ∧ z.val.testBit 1=false) := by decide +kernel
  have u := h.prefix t (by omega)
  have v := f ⟨t,l⟩ ⟨word (run x t) 9 4,short ..⟩ u.2
  dsimp only at v
  rw [Center.word_bit _ _ (by decide),Center.word_bit _ _ (by decide)] at v
  rw [fires,u.1 _ (by decide),u.1 _ (by decide),
    show (47:Int)+39*↑t+(7-9)=45+39*↑t by omega,
    show (47:Int)+39*↑t+(8-9)=46+39*↑t by omega]
  exact v

theorem before (h : Armed x (site 0)) (t : Nat)
    (q : ∀ i≤t+16, ¬lit (run x i)) : ¬panel.fires (run x t) := by
  by_cases e : ∃ j≤t/11,release x (site 0) j
  · obtain ⟨k,l,v⟩ := e
    obtain ⟨j,p⟩ := earliest (x:=x) (a:=site 0) ⟨k,v⟩
    have g : j≤k := by
      by_cases w : k<j
      · exact False.elim (p.2 _ w v)
      omega
    have d : t<11*j+2 := by
      by_cases s : 11*j+flightTime 0≤t+16
      · exact False.elim (q _ s (h.report p).1)
      unfold flightTime at s;omega
    have u := ((h.start p).run (t-11*j)).1
    rw [←run_add,show 11*j+(t-11*j)=t by omega,Nat.zero_add] at u
    have b : run x t 8=false := by
      rw [u 8 (by unfold center site;omega)]
      rcases (show t-11*j=0 ∨ t-11*j=1 by omega) with y|y <;> rw [y] <;> decide
    rw [fires,b]
    simp
  have z := h.hold (k:=t/11) (fun j l v => e ⟨j,l,v⟩)
  have a := standbyDark z (t%11) (by omega)
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at a
  exact a

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cut
