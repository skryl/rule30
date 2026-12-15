import Rule30.ForwardLoomChorusDecode

/-! The first violation ends with the original missing high at site 2.
The five actual conjunctions at that point are 10100. -/
namespace Rule30.ForwardLoom.Chorus
open Rotor.Front.Pair.Compass.Queue.Flare

def position (n t : Nat) : Phase := ⟨(7*n+t)%11,by omega⟩

theorem position_add (n t j : Nat) :
    position n (t+j)=advance (position n t) j := by
  apply Fin.ext
  dsimp only [position,advance]
  omega

theorem idleBit (n t : Nat) :
    (bit (Column.offset n t) && bit (Column.offset n t+2))=pulse (position n t) := by
  have table : ∀ p : Phase,
      (bit (38+39*↑p.val) && bit (40+39*↑p.val))=pulse p := by
    decide +kernel
  rw [←table]
  congr 1 <;> exact same (by unfold Column.offset site;dsimp only [position];omega)

variable {x : Row} {t b n : Nat}

theorem holds (a : ∀ j<t+1, sample x j=pulse (position n j)) :
    ¬alarm x t := by
  rintro ⟨l,g⟩
  apply g
  refine ⟨position n (t-4),fun j => ?_⟩
  rw [a _ (by omega),position_add]

theorem steady (h : Armed x (site n)) (r : ¬rings x) (t : Nat) :
    sample x t=pulse (position n t) := by
  rw [sample,Echo.idle h r 0 (by unfold site;omega),
    Echo.idle h r 2 (by unfold site;omega)]
  rw [←idleBit]
  congr 1 <;> exact same (by unfold Column.offset;omega)

theorem western (h : Armed x (site n)) (e : first x (b+1)) (a : t<b) :
    run x t 0=bit (Column.offset n t) := by
  obtain ⟨k,p,v⟩ := (h.exact _).mp e
  by_cases l : 11*k≤t
  · have f := (h.start p).run (t-11*k)
    have u := f.1 0 (by unfold center site;unfold flightTime at v;omega)
    rw [←run_add,show 11*k+(t-11*k)=t by omega] at u
    rw [u]
    exact same (by unfold phase center Column.offset;omega)
  have g : ∀ j≤t/11,¬release x (site n) j := fun j _ => p.2 _ (by omega)
  have z := ((h.hold g).prefix (t%11) (by omega)).1 0 (by unfold site;omega)
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at z
  rw [z]
  exact same (by unfold Column.offset;omega)

theorem timing (h : Armed x (site n)) (e : first x (b+1)) :
    (∀u<b, sample x u=pulse (position n u)) ∧
    position n b=6 ∧ sample x b=false ∧ 11≤b := by
  have c := Column.Heartbeat.clock h e
  refine ⟨fun u l => ?_,?_,?_,c.1⟩
  · rw [sample,western h e l,c.2.1 _ l]
    exact idleBit n u
  · obtain ⟨k,_,a⟩ := (h.exact _).mp e
    unfold flightTime at a
    apply Fin.ext
    change (7*n+b)%11=6
    omega
  · simp [sample,c.2.2.2]

theorem onset (h : Armed x (site n)) (e : first x (b+1)) : earliestReport x b := by
  obtain ⟨i,q,c,l⟩ := timing h e
  refine ⟨⟨by omega,?_⟩,fun u v => holds (n:=n) (fun j a => i j (by omega))⟩
  rintro ⟨p,w⟩
  have m : position n (b-4)=p := by
    apply unique
    intro j
    rw [←position_add,←i _ (by omega)]
    exact w ⟨j.val,by omega⟩
  have z : sample x (b-4+4)=pulse (advance p 4) := w ⟨4,by decide⟩
  rw [←m,←position_add,Nat.sub_add_cancel (by omega : 4≤b),c,q] at z
  exact (by decide : false≠pulse 6) z

theorem restart (h : Armed x (site n)) (s : Nat) :
    listening x s ↔ rings x := by
  constructor
  · rintro ⟨u,_,f⟩
    exact Classical.byContradiction (fun r => holds (n:=n) (fun i _ => steady h r i) f)
  · exact fun r => hear h r s

end Rule30.ForwardLoom.Chorus
