import Rule30.WatchHeadCanalSoloLimitFourBound

/-! A sharp example with four selectable slots and no constraints
on the eastern continuation. The second control uses two cells. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.LimitFour
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)

def patch (a b c d : Bool) :=
  0x7b4d547f0ea9c7f2a ^^^ (a.toNat<<<34) ^^^ (b.toNat<<<35) ^^^
    (b.toNat<<<37) ^^^ (c.toNat<<<48) ^^^ (d.toNat<<<68)

variable {x : Row} {j : Int} {a b c d : Bool}

theorem opening (h : Prefix x j 69 (patch a b c d)) : Retry.Ready x j a :=
  h.shorten (by decide) ((show ∀a b c d,Packet.agree 35 (patch a b c d)
    (Retry.slot a)=true by decide +kernel) a b c d)

theorem second (h : Prefix x j 69 (patch false true c d)) :
    Retry.Ready (run x 22) (j+2) true := by
  have p := h.shorten (m:=47) (v:=0x47d8ea9c7f2a) (by decide)
    (by cases c <;> cases d <;> decide +kernel)
  have q := p.forced (m:=43) (a:=0x39f2a9c7f2a) (by decide +kernel)
  rw [show (22:Nat)=11+11 by decide,run_add,show j+2=j+1+1 by omega]
  exact q.forced (by decide +kernel)

theorem third (h : Prefix x j 69 (patch false false true d)) :
    Retry.Ready (run x 22) (j+2) false ∧ Retry.Ready (run x 44) (j+4) true := by
  have p := h.shorten (m:=55) (v:=0x5447f0ea9c7f2a) (by decide)
    (by cases d <;> decide +kernel)
  have q := p.forced (m:=51) (a:=0x273b1ea9c7f2a) (by decide +kernel)
  have r := q.forced (m:=45) (a:=0xc80ea9c7f2a) (by decide +kernel)
  rw [←run_add,show j+1+1=j+2 by omega] at r
  have u := r.forced (m:=41) (a:=0x12b2a9c7f2a) (by decide +kernel)
  have v := u.forced (m:=35) (a:=Retry.slot true) (by decide +kernel)
  rw [←run_add,←run_add,show j+2+1+1=j+4 by omega] at v
  exact ⟨r.shorten (by decide) (by decide +kernel),v⟩

theorem full (h : Prefix x j 69 (patch false false false d)) :
    Retry.Ready (run x 22) (j+2) false ∧ Retry.Ready (run x 44) (j+4) false ∧
      Prefix (run x 55) (j+5) 40 (Retry.fuse (!d)) := by
  cases d
  · have p := h.forced (m:=65) (a:=0x82f743b1ea9c7f2a) (by decide +kernel)
    have q := p.forced (m:=61) (a:=0x1616fe80ea9c7f2a) (by decide +kernel)
    have r := q.forced (m:=57) (a:=0xf7b67b2a9c7f2a) (by decide +kernel)
    have s := r.forced (m:=51) (a:=0x1978ea9c7f2a) (by decide +kernel)
    have u := s.forced (m:=40) (a:=Retry.fuse true) (by decide +kernel)
    simp only [←run_add,Int.add_assoc] at q s u
    exact ⟨q.shorten (by decide) (by decide +kernel),s.shorten (by decide) (by decide +kernel),u⟩
  have p := h.forced (m:=66) (a:=0xe2f743b1ea9c7f2a) (by decide +kernel)
  have q := p.forced (m:=60) (a:=0x476fe80ea9c7f2a) (by decide +kernel)
  have r := q.forced (m:=53) (a:=0xe367b2a9c7f2a) (by decide +kernel)
  have s := r.forced (m:=50) (a:=0x35978ea9c7f2a) (by decide +kernel)
  have u := s.forced (m:=40) (a:=Retry.fuse false) (by decide +kernel)
  simp only [←run_add,Int.add_assoc] at q s u
  exact ⟨q.shorten (by decide) (by decide +kernel),s.shorten (by decide) (by decide +kernel),u⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.LimitFour
