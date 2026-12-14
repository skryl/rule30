import Rule30.Quad.GliderBound

/-! Two signals with a single differing bit propagate through the
same word at the same speed. Every higher continuation is allowed. -/
namespace Rule30.Quad.Glider.Courier
open Packet Plan.Packed Ruler

def word : Nat :=
  0x2e35eaa20f64412ed737dc0837bcf96bc09dd7c13bbd130d279fecaaa45395410dab20495d4280172d5374dceeac29744fbb03450d2bfe579c1bf04f40258758165e3542aa3d5

def mark (q : Bool) := 0x29c0462e1bf ||| (q.toNat <<< 45)

private def route : Bool → List Fringe.Segment
  | false =>
    [.hop 4 2,.hop 3 2,
     .wave 11 587 0xffffffffffffffff346460446460404460aba3aba3aba3aba32c6c6844646848442027a727a727a727a72e6c2a4426680a44203737373737373737240c048c8804048c80e6c6a4466684a4460bfbfbfbfbfbfbfbf2e6c6a4c66684a4c60,
     .hop 7 3,.hop 4 4,.hop 4 4,.hop 6 3,.hop 4 3,.hop 3 3,.hop 6 3,.hop 6 3,
     .hop 4 3,.hop 4 3,.hop 3 3,.hop 6 2,.hop 3 3,.hop 5 3,
     .wave 16 478 0x8c8c8c8c8c8c8c8c3040404000204000000108080801080800000802180008021801090018000900100001120112011201120204800080000000000004800400048000000040084000400840040404048004040480c4c48444448484440aeaeaeaeaeaeaeae266462446660424460bb3bbb3bbb3bbb3b280c484c4408484c40e6c6a4c66684a4c60,
     .hop 2 2,.hop 5 4,.hop 4 3,.hop 3 3,.hop 4 3,.hop 5 4,.hop 5 3,.hop 3 3,
     .hop 4 3,.hop 4 3,.hop 4 3,.hop 7 3,.hop 10 6,.hop 3 3,.hop 4 3,.hop 4 3,
     .hop 8 3,.hop 3 2,.hop 4 3,.hop 3 3,.hop 5 3,.hop 5 3,.hop 4 4,.hop 5 2,
     .hop 3 3,.hop 3 3,.hop 4 3,.hop 6 3,.hop 6 3,.hop 4 2,.hop 4 4,.hop 4 2,
     .hop 8 5,.hop 3 3,.hop 4 3,.hop 3 3,.hop 6 2,.hop 3 3,.hop 4 3,.hop 3 3,
     .hop 5 3,.hop 3 3,.hop 5 3,.hop 4 3,.hop 4 3,.hop 4 3,.hop 6 2,.hop 4 3,
     .hop 6 3,.hop 6 3,.hop 4 3,.hop 5 3,.hop 3 3,.hop 8 2,.hop 3 3,.hop 3 3,
     .hop 4 3,.hop 5 3,.hop 4 3,.hop 3 2,.hop 5 2,.hop 3 3,.hop 6 3,.hop 3 3,
     .hop 7 2,.hop 3 3,.hop 5 3,.hop 3 3,.hop 4 4,.hop 6 3,.hop 4 3,.hop 5 3,
     .hop 6 3]
  | true =>
    [.hop 2 1,
     .wave 20 580 0x57175717571757172c8c84888884848880aea6aea6aea6aea62224624466204244201393219313932193199891889990818890b3b3b3b3b3b3b3b3282c484c0428484c00674621c6674621c611107018711070187150c858819048488100616249706162497151415049914040490c7d58555c7d585551e495e494e495e4941179625121796251210849084901481849051c958c9914848c90e7d7e5d7e7d7e5d71f7d7f5d7f7d7f5d71,
     .hop 5 3,.hop 3 3,.hop 3 2,.hop 4 2,.hop 2 2,.hop 6 2,.hop 4 2,
     .wave 10 531 0xffffffffffffffff346440444460404440a3a2a3a2a3a2a3a220486040202840402008090849010808490c9c94889894848890afafafafafafafaf2e6c6a4466684a4460bfbfbfbfbfbfbfbf2e6c6a4c66684a4c60,
     .hop 5 4,
     .wave 19 503 0xdddddddddddddddd3464604424604044202b2b2b2b2b2b2b2b280828406408084060a685a405a685a4051c1d18150c1d18150100942094009420941514050081140500809514951495149514200842080008420800584058401840584007434743474347434208080848000808480c8c84888884848880aeaeaeaeaeaeaeae266462446660424460bb3bbb3bbb3bbb3b280c484c4408484c40e6c6a4c66684a4c60,
     .hop 4 3,.hop 4 3,.hop 6 3,.hop 3 3,.hop 4 3,.hop 5 2,
     .wave 14 453 0xffffffffffffffff3040604060204000608989088989080881023a323a323a323a3282c280424280804200707050707070507140c140c1804040c1046474447464744471c6c7c447c6c7c4471c6d7c457c6d7c4571e6d7e457e6d7e4571e7d7e557e7d7e5571e7d7e5d7e7d7e5d71f7d7f5d7f7d7f5d71,
     .hop 2 2,.hop 5 2,
     .wave 13 428 0xffffffffffffffff346060406460404060ab29ab29ab29ab29200448044000484440a082a086208080860c4d5c455c4d5c4551e6d4e454e6d4e45416757655667576556107872587078725871d9c158c1994058c107737773777377737240c848c8804848c80e6c6a4c66684a4c60,
     .hop 2 2,.hop 12 8,.hop 2 2,.hop 7 2,.hop 4 3,.hop 3 3,.hop 4 3,.hop 4 3,
     .hop 4 3,.hop 10 2,.hop 3 3,.hop 3 3,.hop 7 3,.hop 5 3,.hop 5 3,.hop 5 3,
     .hop 3 3,.hop 4 3,.hop 7 2,.hop 3 3,.hop 4 3,.hop 7 2,.hop 4 3,.hop 3 3,
     .hop 4 3,.hop 6 3,.hop 5 3,.hop 3 3,.hop 3 3,.hop 4 3,.hop 10 7,.hop 2 2,
     .hop 5 2,.hop 4 4,.hop 4 4,.hop 5 3,.hop 3 3,.hop 3 3,.hop 4 3,.hop 9 2,
     .hop 3 3,.hop 13 7,.hop 4 3,.hop 3 3,.hop 5 3,.hop 4 3,.hop 3 3,.hop 8 2,
     .hop 3 3,.hop 4 3,.hop 3 3,.hop 4 3,.hop 6 2,.hop 4 3,.hop 7 2,.hop 3 3,
     .hop 3 3,.hop 3 3,.hop 9 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem routeCheck (q : Bool) :
    Fringe.span (route q)=424 ∧
    Fringe.verify 46 (mark q) 39 608 (join 1 562 word (mark q)) (route q)=true := by
  decide +revert +kernel

variable {x : Row} {j : Int} {q : Bool}

theorem transmit (h : Has x j 562 word) (e : Has x (j+562) 46 (mark q)) :
    Quiet x j 39 424 ∧ Has (frame x 424) j 46 (mark q) := by
  have c := Fringe.verified (h.append e) (routeCheck q).2
  rwa [(routeCheck q).1] at c

end Rule30.Quad.Glider.Courier
