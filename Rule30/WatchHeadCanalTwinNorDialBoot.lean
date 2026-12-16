import Rule30.WatchHeadCanalTwinNorDial

/-! The first five commands of the timing-sensitive tag tape.
The schedule is the same even for inputs with different first emptiness. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Dial
open ForwardLoom.Braid (view)
open Meter.Thirteen
set_option Elab.async false

def sim (p : Two.Data) (k : Nat) : Row := fun j =>
  let t := beginAt k
  if k<3 then (Packet.evolve (packed p) t).testBit (j.toNat-(70+t))
  else (Packet.evolve (Dial.key p) (t-18)).testBit (j.toNat-(69+(t-18)))

theorem samples : ∀a b : Bool,∀k : Fin 5,
    boot (sim (a,b) k.val) k.val=(Split.current (a,b) k.val).tape := by decide +kernel

theorem Start.boots {x : Row} {d : Int} {p : Two.Data} {k : Nat}
    (h : Start x d p) (e : k<5) :
    boot (run (view x d) (beginAt k)) k=(Split.current p k).tape := by
  have u : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases u with rfl|rfl|rfl|rfl|rfl
  · have a := (h.front.after (m:=36) 0 (by decide))
    have r := samples p.1 p.2 ⟨0,by decide⟩
    simp only [boot,beginAt,sim] at r ⊢
    have p101 : (Packet.evolve (packed p) 0).testBit (101-(70:Nat))=
        run (view x d) 0 101 := a 31 (by decide)
    have p72 : (Packet.evolve (packed p) 0).testBit (72-(70:Nat))=
        run (view x d) 0 72 := a 2 (by decide)
    have p105 : (Packet.evolve (packed p) 0).testBit (105-(70:Nat))=
        run (view x d) 0 105 := a 35 (by decide)
    have p70 : (Packet.evolve (packed p) 0).testBit (70-(70:Nat))=
        run (view x d) 0 70 := a 0 (by decide)
    rw [←p101,←p72,←p105,←p70]
    exact r
  · have a := (h.front.after (m:=34) 1 (by decide))
    have r := samples p.1 p.2 ⟨1,by decide⟩
    simp only [boot,beginAt,sim] at r ⊢
    have p71 : (Packet.evolve (packed p) 1).testBit (71-(71:Nat))=
        run (view x d) 1 71 := a 0 (by decide)
    have p104 : (Packet.evolve (packed p) 1).testBit (104-(71:Nat))=
        run (view x d) 1 104 := a 33 (by decide)
    have p73 : (Packet.evolve (packed p) 1).testBit (73-(71:Nat))=
        run (view x d) 1 73 := a 2 (by decide)
    have p100 : (Packet.evolve (packed p) 1).testBit (100-(71:Nat))=
        run (view x d) 1 100 := a 29 (by decide)
    rw [←p71,←p104,←p73,←p100]
    exact r
  · have a := (h.front.after (m:=32) 2 (by decide))
    have r := samples p.1 p.2 ⟨2,by decide⟩
    simp only [boot,beginAt,sim] at r ⊢
    have p101 : (Packet.evolve (packed p) 2).testBit (101-(72:Nat))=
        run (view x d) 2 101 := a 29 (by decide)
    have p103 : (Packet.evolve (packed p) 2).testBit (103-(72:Nat))=
        run (view x d) 2 103 := a 31 (by decide)
    have p72 : (Packet.evolve (packed p) 2).testBit (72-(72:Nat))=
        run (view x d) 2 72 := a 0 (by decide)
    have p73 : (Packet.evolve (packed p) 2).testBit (73-(72:Nat))=
        run (view x d) 2 73 := a 1 (by decide)
    rw [←p101,←p103,←p72,←p73]
    exact r
  · have a := (h.key.after (m:=23) 2 (by decide))
    have r := samples p.1 p.2 ⟨3,by decide⟩
    simp only [boot,beginAt,sim] at r ⊢
    have p73 : (Packet.evolve (Dial.key p) 2).testBit (73-(71:Nat))=
        run (view x d) 20 73 := a 2 (by decide)
    have p91 : (Packet.evolve (Dial.key p) 2).testBit (91-(71:Nat))=
        run (view x d) 20 91 := a 20 (by decide)
    have p71 : (Packet.evolve (Dial.key p) 2).testBit (71-(71:Nat))=
        run (view x d) 20 71 := a 0 (by decide)
    have p90 : (Packet.evolve (Dial.key p) 2).testBit (90-(71:Nat))=
        run (view x d) 20 90 := a 19 (by decide)
    have p93 : (Packet.evolve (Dial.key p) 2).testBit (93-(71:Nat))=
        run (view x d) 20 93 := a 22 (by decide)
    rw [←p73,←p91,←p71,←p90,←p93]
    exact r
  · have a := (h.key.after (m:=19) 4 (by decide))
    have r := samples p.1 p.2 ⟨4,by decide⟩
    simp only [boot,beginAt,sim] at r ⊢
    have p89 : (Packet.evolve (Dial.key p) 4).testBit (89-(73:Nat))=
        run (view x d) 22 89 := a 16 (by decide)
    have p78 : (Packet.evolve (Dial.key p) 4).testBit (78-(73:Nat))=
        run (view x d) 22 78 := a 5 (by decide)
    have p73 : (Packet.evolve (Dial.key p) 4).testBit (73-(73:Nat))=
        run (view x d) 22 73 := a 0 (by decide)
    have p91 : (Packet.evolve (Dial.key p) 4).testBit (91-(73:Nat))=
        run (view x d) 22 91 := a 18 (by decide)
    rw [←p89,←p78,←p73,←p91]
    exact r

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Dial
