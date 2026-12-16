import Rule30.TrackLyricChase
import Rule30.CompassQueueFlareCutPin

/-! Twelve spatial cells spell 0001 followed by the full 01101001
flag. No translation of the periodic exterior contains that word.
Two small cones at the incoming wave exclude every premature match. -/
namespace Rule30.TrackLyric.Chase
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word)
open Packet (Has evolve)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1500

variable {x : Row} {t : Nat}

theorem absent (t : Nat)
    (h : ∀i : Fin 12,run x t (577+↑t+↑i.val)=bit (38+(577+↑t+↑i.val)+39*↑t)) :
    ¬signal x t := by
  have miss : ∀r : Fin 143,¬∀j : Fin 12,bit (↑r.val+↑j.val)=(2408:Nat).testBit j.val :=
    by decide +kernel
  let k := 38+(577+(t:Int))+39*↑t
  intro e
  apply miss ⟨(k%143).toNat,by omega⟩
  intro j
  have a := h j
  rw [same (j:=↑(k%143).toNat+↑j.val) (by unfold k;omega)] at a
  exact a.symm.trans (e j)

theorem decode (h : word (run x t) (577+↑t) 12=2408) : signal x t := by
  intro i
  rw [←Center.word_bit (run x t) (577+↑t) i.isLt,h]

theorem leading (h : signal x t) : word (run x t) (577+↑t) 5=8 := by
  apply Cut.packedWord (z:=8)
  intro i l
  rw [h ⟨i,by omega⟩]
  exact (by decide +kernel : ∀j : Fin 5,(8:Nat).testBit j.val=(2408:Nat).testBit j.val) ⟨i,l⟩

theorem present (h : Cut.PulseAt x 9 true) : word (run x 4) 3 12=2408 := by
  have u := (Cut.prepare h.1 10).after 4 (m:=31) (by decide)
  rw [Cut.chip u (r:=19) (by decide) (by decide),h.2]
  decide +kernel

theorem near (h : Cut.PulseAt x 9 true) (l : t<4) :
    word (run x t) (-1+↑t) 5≠8 := by
  have u := (Cut.prepare h.1 10).after t (m:=24) (by omega)
  rw [Cut.chip u (r:=19) (by omega) (by decide),h.2]
  exact (by decide +kernel : ∀i : Fin 4,
    (evolve (Cut.rowBits (Cut.profile true)) i.val >>> 19)%2^5≠8) ⟨t,l⟩

def leadingBits := Plan.Packed.join 1 20 0xf2f9c (Cut.rowBits (Cut.profile false))

theorem approach (h : Cut.PulseAt x 9 false) (l : 14≤t) (a : t≤25) :
    word (run x t) (-40+↑t) 5≠8 := by
  have b : Has x (-40) 20 0xf2f9c := by
    intro i e
    rw [h.1 _ (by omega),show (47:Int)+(-40+↑i-9)= -2+↑i by omega]
    exact (by decide +kernel : ∀j : Fin 20,
      (0xf2f9c:Nat).testBit j.val=bit (-2+↑j.val)) ⟨i,e⟩
  have c := Cut.prepare h.1 10
  rw [h.2] at c
  have z : Has x (-40) 59 leadingBits := b.append c
  rw [Cut.packedWord (z.after t (by omega))]
  exact (by decide +kernel : ∀i : Fin 26,14≤i.val → evolve leadingBits i.val%2^5≠8) ⟨t,by omega⟩ l

end Rule30.TrackLyric.Chase
