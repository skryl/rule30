import Rule30.WatchHeadCanalSoloTriplePath

/-! Every allowed truth mask has a concrete fixed western strip
for either compatible preceding bit. Regenerate lookup using
watch_head_canal_solo_triple.py --certificate. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Triple
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll)
open Packet (agree)
set_option maxHeartbeats 90000000

structure Circuit where
  width : Nat
  seed : Nat
  paths : List (List Nat)

def Circuit.check (c : Circuit) (p : Bool) (m : Nat) :=
  decide (0<c.width ∧ c.width≤68) && (c.seed.testBit (c.width-1) == p) &&
    (List.range 8).all (fun i => proofPath (m.testBit i) (c.width+3)
      (join 1 c.width c.seed i) (c.paths[i]?.getD []))

def lookup : Bool → Nat → Circuit
  | false, 0x00 => ⟨33,0xaa9c7f2a,
    [[],[],[],[],[],[],[],[]]⟩
  | false, 0x01 => ⟨62,0x97e93072a9c7f2a,
    [[59,54,50,45,40],[58,53,50,44,40],[62,57,50,44,40],[58,53,50,44,40],[61,55,52,46,41],[61,55,52,46,41],[62,57,50,44,40],[58,53,50,44,40]]⟩
  | false, 0x10 => ⟨45,0x9172a9c7f2a,
    [[40,35],[44,36],[40,35],[40,35],[45,41],[45,42],[39,35],[40,35]]⟩
  | false, 0x11 => ⟨45,0x5cf2a9c7f2a,
    [[42,38],[40,35],[41,35],[40,35],[42,38],[40,35],[41,35],[45,42]]⟩
  | false, 0x44 => ⟨46,0x9172a9c7f2a,
    [[44,36],[40,35],[45,41],[39,35],[44,37],[43,37],[45,41],[43,39]]⟩
  | false, 0x45 => ⟨50,0xf3852a9c7f2a,
    [[48,44,38],[48,42,35],[48,44,38],[49,42,35],[48,42,35],[51,47,42],[48,44,38],[48,42,35]]⟩
  | false, 0x54 => ⟨48,0x5d212a9c7f2a,
    [[45,41,37,33],[45,41,37,33],[46,42,38],[45,41,37,33],[46,42,38],[46,41,37,33],[46,42,38],[45,41,37,33]]⟩
  | false, 0x55 => ⟨44,0x6972a9c7f2a,
    [[42,38],[40,35],[44,39],[40,35],[44,39],[42,37],[43,38],[40,35]]⟩
  | false, 0xaa => ⟨46,0x4f8ea9c7f2a,
    [[43,36],[45,38],[44,36],[45,38],[43,36],[45,38],[44,36],[46,38]]⟩
  | false, 0xab => ⟨44,0x1972a9c7f2a,
    [[42,38],[43,38],[43,38],[43,38],[41,36],[43,38],[40,35],[44,39]]⟩
  | false, 0xba => ⟨51,0x1d2a52a9c7f2a,
    [[48,42,36],[48,45,38],[49,42,36],[48,45,38],[48,45,38],[48,45,38],[49,42,36],[51,45,38]]⟩
  | false, 0xbb => ⟨48,0x5810ea9c7f2a,
    [[46,42,38],[46,42,38],[45,39,35],[47,42,38],[48,45,40],[47,42,38],[45,39,35],[46,42,38]]⟩
  | false, 0xee => ⟨49,0xecf9ea9c7f2a,
    [[45,39,33],[45,43,39],[48,44,40],[45,43,39],[48,39,33],[48,43,39],[47,44,40],[45,43,39]]⟩
  | false, 0xef => ⟨51,0x29d072a9c7f2a,
    [[49,45,38],[49,45,38],[49,45,38],[49,45,38],[48,44,36],[50,45,38],[49,45,38],[49,45,38]]⟩
  | false, 0xfe => ⟨68,0xcd5f79322a9c7f2a,
    [[63,59,53,49,44,41,36],[66,58,54,52,48,44,39],[67,61,54,52,48,44,39],[65,58,54,52,48,44,39],[65,59,54,52,48,44,39],[69,66,60,52,48,44,39],[64,58,54,52,48,44,39],[65,58,54,52,48,44,39]]⟩
  | false, 0xff => ⟨36,0x4ea9c7f2a,
    [[],[],[],[],[],[],[],[]]⟩
  | true, 0x00 => ⟨33,0x1aa9c7f2a,
    [[],[],[],[],[],[],[],[]]⟩
  | true, 0x01 => ⟨52,0xfc3f1ea9c7f2a,
    [[51,47,43],[49,43,36],[49,43,36],[48,43,37],[50,46,39],[52,46,40],[52,43,36],[48,43,37]]⟩
  | true, 0x10 => ⟨51,0x7567b2a9c7f2a,
    [[48,44,36],[48,44,36],[48,44,36],[48,44,36],[48,45,38],[48,44,36],[48,44,36],[50,48,42]]⟩
  | true, 0x11 => ⟨45,0x18772a9c7f2a,
    [[42,38],[43,38],[44,38],[40,35],[43,39],[43,38],[43,38],[40,35]]⟩
  | true, 0x46 => ⟨45,0x1f172a9c7f2a,
    [[43,39],[42,38],[42,38],[40,35],[43,37],[43,37],[45,41],[41,35]]⟩
  | true, 0x47 => ⟨50,0x23a9aea9c7f2a,
    [[48,44,38],[48,44,38],[48,44,38],[49,45,37],[48,42,35],[49,45,37],[48,44,38],[48,42,35]]⟩
  | true, 0x56 => ⟨48,0xecf9ea9c7f2a,
    [[45,39,33],[45,43,39],[45,43,39],[45,39,33],[47,44,40],[48,41,35],[45,43,39],[45,39,33]]⟩
  | true, 0x57 => ⟨48,0x83212a9c7f2a,
    [[46,42,38],[46,42,38],[46,42,38],[45,41,37,33],[46,42,38],[45,41,37,33],[48,42,38],[45,41,37,33]]⟩
  | true, 0xa8 => ⟨44,0xe972a9c7f2a,
    [[40,35],[41,36],[41,36],[43,38],[43,38],[43,38],[41,36],[42,38]]⟩
  | true, 0xa9 => ⟨51,0x764652a9c7f2a,
    [[47,45,38],[50,42,36],[50,42,36],[48,45,38],[48,42,36],[51,45,38],[50,42,36],[48,45,38]]⟩
  | true, 0xb8 => ⟨51,0x47f132a9c7f2a,
    [[48,42,36],[49,42,36],[49,42,36],[50,44,38],[50,44,38],[50,44,38],[49,42,36],[50,44,38]]⟩
  | true, 0xb9 => ⟨52,0xc98252a9c7f2a,
    [[47,45,38],[50,47,42],[50,47,42],[50,45,38],[51,46,38],[51,46,38],[50,47,42],[50,45,38]]⟩
  | true, 0xee => ⟨45,0x1e972a9c7f2a,
    [[41,36],[43,38],[44,38],[42,38],[45,36],[45,39],[43,38],[42,38]]⟩
  | true, 0xef => ⟨54,0x3fabdaea9c7f2a,
    [[52,47,42],[51,44,38],[51,44,38],[51,44,38],[54,49,46,42,36,33],[52,47,42],[52,46,41],[52,46,41]]⟩
  | true, 0xfe => ⟨58,0x3e27b28ea9c7f2a,
    [[57,53,48,45,37],[55,53,46,43,39],[55,53,46,43,39],[55,53,46,43,39],[58,53,46,43,39],[58,53,46,43,39],[56,53,46,43,39],[55,53,46,43,39]]⟩
  | true, 0xff => ⟨36,0xcea9c7f2a,
    [[],[],[],[],[],[],[],[]]⟩
  | _, _ => ⟨0,0,[]⟩

theorem allLow : ∀m : Fin 256,allowed false m.val=true →
    (lookup false m.val).check false m.val=true := by decide +kernel
theorem allHigh : ∀m : Fin 256,allowed true m.val=true →
    (lookup true m.val).check true m.val=true := by decide +kernel

theorem allCases (p : Bool) (m : Nat) (l : m<256) (h : allowed p m=true) :
    (lookup p m).check p m=true := by
  cases p
  · exact allLow ⟨m,l⟩ h
  exact allHigh ⟨m,l⟩ h

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Triple
